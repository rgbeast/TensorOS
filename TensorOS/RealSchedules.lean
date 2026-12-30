module

public import TensorOS.Blocks

@[expose] public section

/-!
# Closure of scheduled words under balanced reflection cuts

The seam is unmarked in each doubled word. A reflected tensor phase
may change between generations, but always has modulus one.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Gaps.Blocks
open scoped Classical
variable {I A ι : Type} {K : PairKernel I} {δ C : ℝ} {n m l r b : ℕ} (B : Blocks A K δ)

def family : Newton.Ensemble := fun ι n f =>
  0 < n ∧ ∃ (_ : Fintype ι) (p : Marks ι n) (a : Fin n → A) (c : ℂ),
    ‖c‖ = 1 ∧ ∀ j, f j = c * Newton.gridValues (B.product p a) j

variable [fi : Fintype ι]

lemma member (hn : 0 < n) (p : Marks ι n) (a : Fin n → A) :
    B.family ι n (Newton.gridValues (B.product p a)) :=
  ⟨hn,fi,p,a,1,norm_one,fun _ => (one_mul _).symm⟩

lemma doubled (hn : 0 < n) (p : Marks ι n) (a : Fin n → A) :
    B.family (ι ⊕ ι) (n+n) (Newton.diagonal K (B.samples p a)) := by
  refine ⟨by omega,inferInstance,p.double,joined (B.dual ∘ a) a,(B.phase a)⁻¹,
    by rw [norm_inv,B.unit,inv_one],fun j => ?_⟩
  have h : B.phase a ≠ 0 := norm_ne_zero_iff.mp ((B.unit a).trans_ne one_ne_zero)
  rw [B.double_samples,inv_mul_cancel_left₀ h]

lemma cut {p : Marks ι (n+m)} {e : Option (Fin l ⊕ Fin r) ≃ ι} (h : Split p e)
    (hl : l ≤ r+1) (hr : r ≤ l+1) (a : Fin (n+m) → A) {c : ℂ} (hc : ‖c‖ = 1)
    {f : (ι → ℕ) → ℂ} (he : ∀ j, f j = c * Newton.gridValues (B.product p a) j) :
    Nonempty (Newton.Cut K B.family (n+m) f) := by
  refine ⟨{
    left := Fin l
    right := Fin r
    e := e
    balanced := by simpa using And.intro hl hr
    p := B.samples h.earlier (B.left a)
    q := B.samples h.later (right a)
    u := n+n
    v := m+m
    arity := by omega
    phase := c * B.phase (B.left (n := n) a)
    unit := by rw [norm_mul,hc,B.unit,one_mul]
    real := fun j => by rw [he,B.cut_samples h,mul_assoc]
    first := B.doubled h.sizes.1 h.earlier _
    second := B.doubled h.sizes.2 h.later _ }⟩

theorem closed : Newton.ClosedUnderCuts K B.family where
  positive h := h.1
  split := by
    rintro ι fi n f ⟨_,fi',p,a,c,hc,he⟩ hk
    obtain rfl := Subsingleton.elim fi fi'
    obtain ⟨l,r,e,ho,hl,hr⟩ := p.median hk
    obtain ⟨u,v,rfl,hp⟩ := size_split p (e none)
    exact B.cut (e := e) (p := p) ⟨ho,hp⟩ hl hr a hc he

theorem real_bound (h : B.FactorialBound C b) : Newton.RealBound B.family C b := by
  rintro ι fi n f ⟨hn,fi',p,a,c,hc,he⟩ j
  obtain rfl := Subsingleton.elim fi fi'
  rw [he,norm_mul,hc,one_mul,Newton.gridValues,product]
  exact h hn a _ (p.safe B.margin fun _ => Newton.sample_pos _) (p.bounded B.margin j)

theorem axis (p : Marks ι n) (a : Fin n → A) : Newton.AxisRealization K (B.product p a) := by
  intro i x hx
  obtain ⟨l,r,e,ho,hi⟩ := p.at_index i
  obtain ⟨u,v,rfl,hp⟩ := size_split p (e none)
  let H : Split p e := ⟨ho,hp⟩
  refine ⟨B.packet H.earlier (B.left a) (x ∘ e ∘ some ∘ Sum.inl) (fun _ => hx _),
    B.packet H.later (right a) (x ∘ e ∘ some ∘ Sum.inr) (fun _ => hx _),
    B.phase (B.left (n := u) a), fun t ht => ?_⟩
  have hpos : Newton.positive (update x i t) := by
    intro j
    by_cases h : j = i
    · simpa [h] using ht
    rw [update_of_ne h]; exact hx _
  rw [B.split H a _ hpos]
  have hu (k : Fin l ⊕ Fin r) : e (some k) ≠ i := hi ▸ e.injective.ne (Option.some_ne_none k)
  have h₁ : update x i t ∘ e ∘ some ∘ Sum.inl = x ∘ e ∘ some ∘ Sum.inl :=
    funext fun k => update_of_ne (hu (.inl k)) _ _
  have h₂ : update x i t ∘ e ∘ some ∘ Sum.inr = x ∘ e ∘ some ∘ Sum.inr :=
    funext fun k => update_of_ne (hu (.inr k)) _ _
  simp only [h₁,h₂,hi,update_self]

theorem joint (h : ReflectionKernel K) (hb : B.FactorialBound C b) (hn : 0 < n)
    (p : Marks ι n) (a : Fin n → A) :
    Newton.JointBranch (B.product p a) (Newton.joint (B.product p a))
      (Balance.constant C b n (Fintype.card ι) * 6^Balance.degree b n (Fintype.card ι))
      (Balance.degree b n (Fintype.card ι)) :=
  Newton.joint_branch h B.closed (B.real_bound hb) (B.member hn p a) (B.axis p a)

end Gaps.Blocks

end TensorOS

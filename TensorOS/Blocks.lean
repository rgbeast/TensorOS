module

public import TensorOS.CutMarks

@[expose] public section

/-!
# A reflection law for finite ordered blocks

The letters can be test functions, or point insertions when a real
density is available. The only algebraic input is the factorization
at one real gap. It includes the parity of the reflected tensor word.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Gaps
open JointVacuum (join_order)
variable {I A ι : Type} {K : PairKernel I} {δ : ℝ} {n m l r : ℕ}

structure Blocks (A : Type) (K : PairKernel I) (δ : ℝ) where
  margin : 0 < δ
  dual : A → A
  involutive : Involutive dual
  phase : ∀ {n : ℕ}, (Fin n → A) → ℂ
  unit : ∀ {n : ℕ} (a : Fin n → A), ‖phase a‖ = 1
  value : ∀ {n : ℕ}, (Fin n → A) → (Fin n → ℝ) → ℂ
  state : ∀ {n : ℕ}, (Fin n → A) → (x : Fin n → ℝ) → Safe δ x → I
  law : ∀ {n m : ℕ} (a : Fin n → A) (b : Fin m → A) (x : Fin n → ℝ) (y : Fin m → ℝ)
    (hx : Safe δ x) (hy : Safe δ y) (c s : ℝ), 0 ≤ s →
    value (joined (dual ∘ a) b) (arrange x y c s) = phase a * K (state a x hx) (state b y hy) s

namespace Blocks
variable (B : Blocks A K δ)

/-- Only real schedules in a box growing linearly with the word length
are used. The exponent b is independent of that length. -/
def FactorialBound (C : ℝ) (b : ℕ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (a : Fin n → A) (x : Fin n → ℝ),
    Safe δ x → (∀ i, x i ≤ n*(2*δ+2)) →
    ‖B.value a x‖ ≤ Real.exp (n*(C+b*Real.log n))

def left (a : Fin (n+m) → A) (i : Fin n) := B.dual (a (i.rev.castAdd m))

def right (a : Fin (n+m) → A) := a ∘ Fin.natAdd n

lemma joined_parts (a : Fin (n+m) → A) :
    joined (B.dual ∘ B.left (n := n) a) (right (n := n) a) = a := by
  funext i
  cases i using Fin.addCases <;> simp [joined,join_order,left,right,B.involutive _]

def product [Fintype ι] (p : Marks ι n) (a : Fin n → A) (t : ι → ℝ) :=
  B.value a (p.stamp δ t)

def packet [Fintype ι] (p : Marks ι n) (a : Fin n → A) (t : ι → ℝ) (ht : Newton.positive t) :=
  B.state a _ (p.safe B.margin ht)

def samples [Fintype ι] (p : Marks ι n) (a : Fin n → A) (j : ι → ℕ) :=
  B.packet p a (Newton.sample ∘ j) (fun _ => Newton.sample_pos _)

variable [Fintype ι] {p : Marks ι (n+m)} {e : Option (Fin l ⊕ Fin r) ≃ ι}

lemma split (h : Split p e) (a : Fin (n+m) → A) (t : ι → ℝ) (ht : Newton.positive t) :
    B.product p a t = B.phase (B.left (n := n) a) *
      K (B.packet h.earlier (B.left a) (t ∘ e ∘ some ∘ Sum.inl) (fun _ => ht _))
        (B.packet h.later (right a) (t ∘ e ∘ some ∘ Sum.inr) (fun _ => ht _)) (t (e none)) := by
  unfold packet
  rw [product,(h.pasted t).stamp_eq,
    ← B.law _ _ _ _ _ _ (seamTime n δ (t ∘ e ∘ some ∘ Sum.inl)) _ (ht (e none)).le,
    B.joined_parts]

lemma cut_samples (h : Split p e) (a : Fin (n+m) → A) (j : Option (Fin l ⊕ Fin r) → ℕ) :
    Newton.gridValues (B.product p a) (j ∘ e.symm) =
      B.phase (B.left (n := n) a) * Newton.cutValues K (B.samples h.earlier (B.left a))
        (B.samples h.later (right a)) j := by
  rw [Newton.gridValues,B.split h a (Newton.sample ∘ j ∘ e.symm) (fun _ => Newton.sample_pos _)]
  simp only [Newton.cutValues,Newton.reflected,samples,Function.comp_def,Equiv.symm_apply_apply]

lemma double_samples (q : Marks ι n) (a : Fin n → A) (j : ι ⊕ ι → ℕ) :
    Newton.gridValues (B.product q.double (joined (B.dual ∘ a) a)) j =
      B.phase a * Newton.diagonal K (B.samples q a) j := by
  rw [Newton.gridValues,product,(q.double_pasted _).stamp_eq]
  exact B.law _ _ _ _ (q.safe B.margin (fun _ => Newton.sample_pos _))
    (q.safe B.margin (fun _ => Newton.sample_pos _)) _ 0 le_rfl

end Blocks
end Gaps

end TensorOS

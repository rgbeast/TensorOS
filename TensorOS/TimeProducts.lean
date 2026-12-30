module

public import TensorOS.AtomSeam

@[expose] public section

/-!
# Simultaneous time gaps for tensor Schwinger distributions

The only growth condition here is a bound on real products of probes
in a reflection-stable collection. The proof uses translation
invariance and reflection positivity. It does not assume a holomorphic
extension, a spectral bound or positivity of any Minkowski data.
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace TensorOS
open Gaps
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {δ C : ℝ} {b : ℕ} {ι : Type} {S : Distributions r}

namespace Atom
def Stable (P : Set (Atom r δ)) := ∀ a ∈ P, a.flip ∈ P

def RealGrowth (S : Distributions r) (P : Set (Atom r δ)) (C : ℝ) (b : ℕ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ a : Fin n → Atom r δ, (∀ i, a i ∈ P) →
    ∀ x : Fin n → ℝ, Safe δ x → (∀ i, x i ≤ n*(2*δ+2)) →
      ‖value S a x‖ ≤ Real.exp (n*(C+b*Real.log n))

def blocks (et : E1a S) (hd : 0 < δ) {P : Set (Atom r δ)} (hp : Stable P) :
    Blocks P (gap S) δ where
  margin := hd
  dual a := ⟨a.val.flip,hp _ a.property⟩
  involutive a := Subtype.ext (flip_flip a.val)
  phase a := parity (fun i => (a i).val.label)
  unit _ := parity_norm _
  value a := value S (Subtype.val ∘ a)
  state a := packet (Subtype.val ∘ a)
  law a b x y hx hy c s hs := by
    have hm : Subtype.val ∘ joined ((fun a : P => ⟨a.val.flip,hp _ a.property⟩) ∘ a) b =
        joined (flip ∘ Subtype.val ∘ a) (Subtype.val ∘ b) := by
      unfold joined
      rw [Lists.Cut.join_map]
      rfl
    rw [hm]
    exact law _ _ _ _ hx hy _ _ hs et

variable [Fintype ι]

def scheduled (S : Distributions r) (p : Marks ι n) (a : Fin n → Atom r δ)
    (t : ι → ℝ) := value S a (p.stamp δ t)

lemma scheduled_eq (S : Distributions r) (hd : 0 < δ) (p : Marks ι n) (a : Fin n → Atom r δ)
    (t : ι → ℝ) (ht : Newton.positive t) :
    scheduled S p a t = S (label ∘ a) (packet a _ (p.safe hd ht)).zeroTest :=
  value_safe S _ _ _

theorem joint_times (e : E2 S) (et : E1a S) (hd : 0 < δ) {P : Set (Atom r δ)}
    (hp : Stable P) (hb : RealGrowth S P C b) (hn : 0 < n)
    (p : Marks ι n) (a : Fin n → Atom r δ) (ha : ∀ i, a i ∈ P) :
    Newton.JointBranch (scheduled S p a) (Newton.joint (scheduled S p a))
      (Balance.constant C b n (Fintype.card ι) * 6^Balance.degree b n (Fintype.card ι))
      (Balance.degree b n (Fintype.card ι)) :=
  (blocks et hd hp).joint (E2.hankel e et)
    (fun h w => hb h _ (fun i => (w i).property)) hn p (fun i => ⟨a i,ha i⟩)

end Atom

namespace Gaps
/-- The time increment before every field except the first is free. -/
def all (n : ℕ) : Marks (Fin n) (n+1) where
  pos i := i.val+1
  lower _ := Nat.succ_pos _
  upper i := Nat.succ_lt_succ i.isLt
  inj _ _ h := Fin.ext (Nat.succ.inj h)

end Gaps

end TensorOS

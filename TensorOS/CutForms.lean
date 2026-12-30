module

public import TensorOS.PhaseSplit

@[expose] public section

/-!
# Splitting a localized plane wave at a positive reflection seam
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
namespace Local
open TensorOS.Oscillation
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}

lemma modulus {ξ : Phase n} (h : Pure ξ) (x : Events n) : ‖Complex.exp (ξ x)‖ = 1 := by
  rw [Complex.norm_exp,h,Real.exp_zero]

def initial (k m : ℕ) (i : Fin (k+m) → Index r) := fun j : Fin k => i (j.rev.castAdd m)
def tail (k m : ℕ) (i : Fin (k+m) → Index r) := i ∘ Fin.natAdd k

lemma rejoin (k m : ℕ) (i : Fin (k+m) → Index r) : joined (initial k m i) (tail k m i) = i := by
  funext j
  cases j using Fin.addCases <;> simp [initial,tail,joined,join_order]

namespace Shape
variable {x : Events n} (p : Shape w)

def block (hw : 0 < w) (hx : Ready x w R) (i : Fin n → Index r)
    (ξ : Phase n) (hξ : Pure ξ) : Source r n :=
  ⟨i,p.probe x,p.probe_smooth x,p.probe_compact hw x,hx.positive hw p,ξ,hξ⟩

lemma controlled (hw : 0 < w) (hr : 1 ≤ R) (hx : Ready x w R) {i : Fin n → Index r}
    (hi : ∀ j, i j ∈ Λ) {ξ : Phase n} (hξ : Pure ξ)
    (hn : n ≤ k) (N : ℕ) (hb : ‖ξ‖ ≤ B) :
    (p.block hw hx i ξ hξ).Control Λ k N (17*R+4*w) (amplitude^n)
      (budget w N k) (budget w N k+B) :=
  ⟨hn,hi,p.probe_radius hw hx.bound (by positivity),p.probe_cap hw x hn N,
    add_le_add le_rfl hb⟩

lemma product_cut (k m : ℕ) (y z : Events (k+m)) (t : ℝ) :
    p.probe y z =
      conj (p.reflected.probe (first k m y) (first k m z)) *
        p.probe (second k m y - advance m t) (second k m z - advance m t) := by
  rw [probe,Fin.prod_univ_add,← Equiv.prod_comp (@Fin.revPerm k),probe,probe,map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp [first,reflected]
  · apply Finset.prod_congr rfl
    intro i _
    simp [second]

variable (hw : 0 < w) (i : Fin (k+m) → Index r) {y : Events (k+m)}
    (hx : Ready (first k m y) w R) (hy : Ready (second k m y - advance m τ) w R)
    {ξ : Phase (k+m)} (hξ : Pure ξ)

lemma pairing_norm (S : Distributions r) (ht : 0 < τ) (f : ZeroTest (k+m))
    (c : ℂ) (hc : ‖c‖ = 1)
    (hf : ∀ z, f.val z = c * (Complex.exp (ξ z) * p.probe y z)) :
    ‖S i f‖ =
      ‖gap S (p.reflected.block hw hx (initial k m i) _ (part_re k m ξ hξ).1).base
        (p.block hw hy (tail k m i) _ (part_re k m ξ hξ).2).base τ‖ := by
  let a := p.reflected.block hw hx (initial k m i) _ (part_re k m ξ hξ).1
  let b := p.block hw hy (tail k m i) _ (part_re k m ξ hξ).2
  let g : ZeroTest (k+m) := a.base.pair (b.base.later τ ht.le)
  let u := Complex.exp (rpart k m ξ (advance m τ))
  have he : f = (c*u) • g := by
    apply Subtype.ext
    apply SchwartzMap.ext
    intro z
    rw [hf,split_signal k m ξ z τ,p.product_cut k m y z τ]
    let fA : Test k := a.base.test
    let fB : Test m := (b.base.later τ ht.le).test
    change _ = (c*u) * reflectedProduct fA fB z
    rw [reflected_apply fA fB]
    change _ = (c*u) *
      (conj (Complex.exp (lpart k m ξ (first k m z)) *
         p.reflected.probe (first k m y) (first k m z)) *
       (Complex.exp (rpart k m ξ (second k m z - advance m τ)) *
         p.probe (second k m y - advance m τ) (second k m z - advance m τ)))
    rw [map_mul]
    unfold u
    ring
  rw [he,map_smul,norm_smul,norm_mul,hc,one_mul,modulus (part_re k m ξ hξ).2,one_mul,
    gap_eq _ _ _ ht.le,reflectedForm,norm_mul,parity_norm,one_mul]
  change _ = ‖S (joined (initial k m i) (tail k m i)) g‖
  rw [rejoin]

end Shape
end Local

end TensorOS

module

public import TensorOS.Margins

@[expose] public section

/-!
# Rotating and splitting a real Fourier phase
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

abbrev Phase (n : ℕ) := Events n →L[ℝ] ℂ

def pull (U : Mat) (n : ℕ) : Events n →L[ℝ] Events n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y i => Uᵀ *ᵥ y i
    map_add' := by intro a b; funext i; simp [mulVec_add]
    map_smul' := by intro a b; funext i; simp [mulVec_smul] }

lemma pull_bound (h : Rotation U) (y : Events n) : ‖pull U n y‖ ≤ 4*‖y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  exact fun i => (h.transpose.mul_bound (y i)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (by positivity))

def injA (k m : ℕ) : Events k →L[ℝ] Events (k+m) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => glue y 0
    map_add' := by
      intro a b
      funext i; cases i using Fin.addCases <;> simp [glue,join_order]
    map_smul' := by
      intro a b
      funext i; cases i using Fin.addCases <;> simp [glue,join_order] }

def injB (k m : ℕ) : Events m →L[ℝ] Events (k+m) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => glue 0 y
    map_add' := by
      intro a b
      funext i; cases i using Fin.addCases <;> simp [glue,join_order]
    map_smul' := by
      intro a b
      funext i; cases i using Fin.addCases <;> simp [glue,join_order] }

theorem split (z : Events (k+m)) :
    injA k m (first k m z) + injB k m (second k m z) = z := by
  change glue _ 0 + glue 0 _ = z
  funext i
  cases i using Fin.addCases <;> simp [glue,join_order,first,second]

lemma pull_last (U : Mat) (k m : ℕ) :
    pull U (k+m) (injB k m (advance m 1)) = View.suffix (k+m) k (View.ray U) := by
  funext i
  change Uᵀ *ᵥ (glue 0 (advance m 1) i) = _
  cases i using Fin.addCases with
  | left i => simp [glue,join_order,View.suffix]
  | right i => simp [glue,join_order,View.suffix,View.ray,advance]

variable (k m) (ξ : Phase (k+m))

def lpart : Phase k :=
  Complex.conjCLE.toContinuousLinearMap.comp (ξ.comp (injA k m))

def rpart : Phase m := ξ.comp (injB k m)

lemma part_re (h : Pure ξ) : Pure (lpart k m ξ) ∧ Pure (rpart k m ξ) :=
  ⟨fun x => h (injA k m x),fun y => h (injB k m y)⟩

lemma part_norm : ‖lpart k m ξ‖ ≤ ‖ξ‖ ∧ ‖rpart k m ξ‖ ≤ ‖ξ‖ := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖conj (ξ (glue x 0))‖ ≤ _
    rw [RCLike.norm_conj]
    exact (ξ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (glue_radius le_rfl (by simp)) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact (ξ.le_opNorm (glue 0 x)).trans (mul_le_mul_of_nonneg_left
      (glue_radius (by simp) le_rfl) (norm_nonneg _))

lemma split_signal (z : Events (k+m)) (t : ℝ) :
    Complex.exp (ξ z) =
      Complex.exp (rpart k m ξ (advance m t)) *
        (conj (Complex.exp (lpart k m ξ (first k m z))) *
         Complex.exp (rpart k m ξ (second k m z - advance m t))) := by
  have he := congrArg ξ (split (k := k) (m := m) z)
  rw [map_add] at he
  rw [← he,← Complex.exp_conj,map_sub]
  change Complex.exp (_+_) = Complex.exp (ξ _) *
    (Complex.exp (conj (conj (ξ _))) * Complex.exp (ξ _ - ξ _))
  rw [starRingEnd_self_apply,← Complex.exp_add,← Complex.exp_add]
  congr 1
  abel

end Local

end TensorOS

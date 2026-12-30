module

public import TensorOS.SchwingerView

@[expose] public section

/-!
# Agreement with the TensorWightman point functions

This is one direction of the inverse relation. The family obtained by
Euclidean reconstruction returns the original density at every distinct
configuration and the original distribution on every flat test.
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
open MeasureTheory Separated ComponentData
open Fields (Args basis)
open JointVacuum (chamber)
namespace Reverse
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {F : AnalyticData.Family r} {x : Events n}
variable (h : WightmanAxioms B)

theorem point_eq (p : WickPair S F) (hr : AnalyticData.Represents F B) (e : E3 S)
    (i : Fin n → Index r) :
    EqOn (point h i) (euclideanTrace F i) (clear n) := by
  refine eq_of_times (point_cont h i) (p.moderate i).continuous ?_
  intro y hy
  obtain ⟨σ,hs⟩ := hy.order
  have hu : Injective y := fun _ _ he => hy (congrFun he 0)
  exact (permute h σ i y).symm.trans
    ((ordered h hr (i ∘ σ) hs).trans (p.density.permuted e σ i hu))

lemma flat_congr {f g : Events n → ℂ} (he : EqOn f g (clear n)) (a : ZeroTest n) :
    (fun y => f y * a.val y) = (fun y => g y * a.val y) := by
  funext y
  by_cases hy : Injective y
  · rw [he hy]
  · rw [flat_value a (not_not.mp (mt off_diagonals.mp hy)),mul_zero,mul_zero]

theorem integral (hb : FullBoundary S B) (e : E3 S) (i : Fin n → Index r) (a : ZeroTest n) :
    Integrable (fun x => point h i x * a.val x) ∧
    S i a = ∫ x, point h i x * a.val x := by
  obtain ⟨F,hp,hr⟩ := hb
  rw [flat_congr (point_eq h hp hr e i) a]
  exact ⟨hp.integrable i a,hp.pair i a⟩

end Reverse

variable {Tag : Type} {r : Tag → ℕ}
variable {B : Kernels r} {S : Distributions r}

theorem FullBoundary.input_unique {R : Distributions r} (h : WightmanAxioms B)
    (a : FullBoundary S B) (b : FullBoundary R B) (hs : E3 S) (hr : E3 R) :
    @S = @R := by
  funext n i
  apply ContinuousLinearMap.ext
  intro f
  exact (Reverse.integral h a hs i f).2.trans (Reverse.integral h b hr i f).2.symm

end TensorOS

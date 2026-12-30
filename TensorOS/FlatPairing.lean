module

public import TensorOS.FlatDecay

@[expose] public section

/-!
# From a polynomially singular function to a continuous Euclidean distribution

All tests flat on coincidence diagonals are allowed. Values assigned on
those diagonals are immaterial. The integral is absolutely convergent
and continuous in the subspace Schwartz topology.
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
open MeasureTheory
open scoped Forward
namespace Separated
variable {n : ℕ} {x : Events n} {δ C : ℝ} {N k : ℕ} {F : Events n → ℂ}

lemma Moderate.measurable (h : Moderate F) (f : ZeroTest n) :
    Measurable (fun x => F x * f.val x) := by
  classical
  let g x := F x * f.val x
  have hc : ContinuousOn g (clear n) := h.continuous.mul f.val.continuous.continuousOn
  have hd : ContinuousOn g (clear n)ᶜ := by
    apply (continuousOn_const (c := (0:ℂ))).congr
    intro x hx
    change ¬Injective x at hx
    unfold g
    rw [flat_value f (not_not.mp (mt off_diagonals.mp hx)),mul_zero]
  simpa only [Set.piecewise_same] using!
    hc.measurable_piecewise hd (clear_open n).measurableSet

lemma integrable_weight (n : ℕ) :
    ∃ k : ℕ, Integrable (fun x : Events n => (1+‖x‖)^(-(k:ℝ))) := by
  have h : (volume : Measure (Events n)).HasTemperateGrowth := inferInstance
  exact h.exists_integrable

theorem Moderate.integrable (h : Moderate F) (f : ZeroTest n) :
    Integrable (fun x => F x * f.val x) := by
  obtain ⟨k,hk⟩ := integrable_weight n
  obtain ⟨C,N,hc,he⟩ := h.bound
  exact (hk.mul_const (C * cost N k f.val)).mono'
    (h.measurable f).aestronglyMeasurable (ae_of_all _ (he.majorant hc k f))

def Moderate.linear (h : Moderate F) : ZeroTest n →ₗ[ℂ] ℂ where
  toFun f := ∫ x, F x * f.val x
  map_add' f g := by
    rw [← integral_add (h.integrable f) (h.integrable g)]
    exact integral_congr_ae (ae_of_all _ fun x => mul_add (F x) (f.val x) (g.val x))
  map_smul' c f := by
    change (∫ x, F x * (c * f.val x)) = c * ∫ x, F x * f.val x
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)

theorem Moderate.cont (h : Moderate F) : Continuous h.linear := by
  obtain ⟨k,hk⟩ := integrable_weight n
  obtain ⟨C,N,hc,he⟩ := h.bound
  let w := fun x : Events n => (1+‖x‖)^(-(k:ℝ))
  let b := fun f : ZeroTest n => (∫ x, w x) * (C * cost N k f.val)
  have hb : Continuous b := continuous_const.mul
    (continuous_const.mul ((cost_cont N k n).comp continuous_subtype_val))
  have hz : b 0 = 0 := by change _ * (C * cost N k (0 : Test n)) = _; simp
  apply continuous_of_continuousAt_zero h.linear
  rw [ContinuousAt,map_zero]
  apply squeeze_zero_norm (fun f => ?_)
  · exact hz ▸ hb.tendsto 0
  have hs := norm_integral_le_of_norm_le
    (hk.mul_const (C * cost N k f.val)) (ae_of_all _ (he.majorant hc k f))
  rw [integral_mul_const] at hs
  exact hs

def Moderate.pair (h : Moderate F) : ZeroTest n →L[ℂ] ℂ := ⟨h.linear,h.cont⟩

theorem Moderate.pair_apply (h : Moderate F) (f : ZeroTest n) :
    h.pair f = ∫ x, F x * f.val x := rfl

end Separated

end TensorOS

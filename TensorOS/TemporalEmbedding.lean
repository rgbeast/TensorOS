module

public import TensorOS.TemporalTrace
public import TensorOS.ChartBounds

@[expose] public section

/-!
# Embedding the ordered complex times in the primitive spacetime tube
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
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {B : ComponentData.Kernels r}
  {F : AnalyticData.Family r} {i : Fin n → Index r}
namespace Chronos
open Sites Forward
variable {x : Events n} {z : Fin n → ℂ} {δ : ℝ} {G : FunctionAt n}

def place (x : Events n) (z : Fin n → ℂ) : ComplexPoints n :=
  fun k j => if j = 0 then Complex.I*z k else (x k j:ℂ)

lemma place_diff (x : Events n) : Differentiable ℂ (place x) := by
  apply differentiable_pi.mpr
  intro k
  apply differentiable_pi.mpr
  intro j
  by_cases hj : j = 0 <;> simp [place,hj]
  fun_prop

lemma place_real (x : Events n) (t : Fin n → ℝ) :
    place x (Newton.asComplex t) = wick (config x t) := by
  funext k j
  by_cases hj : j = 0 <;>
    simp [place,wick,config,spatial,time,Wightman.Multiplet.multiplier,Newton.asComplex,hj]

lemma place_imag (x : Events n) (z : Fin n → ℂ) :
    imagPart (place x z) = imagPart (wick (config x (fun j => (z j).re))) := by
  rw [← place_real]
  funext k j
  by_cases hj : j = 0 <;> simp [place,imagPart,hj,Newton.asComplex]

lemma chronological_config (x : Events n) {t : Fin n → ℝ} (h : StrictMono t) :
    config x t ∈ chronological n := by
  intro j k hj
  simpa only [config_time] using! h hj

lemma place_mem (x : Events n) (hz : z ∈ tube n) : place x z ∈ domain (afterFirst n) := by
  rw [domain,mem_preimage,place_imag,← mem_preimage,← domain,wick_mem]
  exact chronological_config x hz

lemma place_margin (x : Events n) (h : Margin δ z) :
    Forward.Margin (afterFirst n) δ (imagPart (place x z)) := by
  rw [place_imag]
  apply Separated.Chart.ordered.margin
  intro j k hj
  rw [config_time,config_time]
  linarith [h j k hj]

lemma place_bound (x : Events n) (z : Fin n → ℂ) : ‖place x z‖ ≤ ‖x‖+‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  by_cases hj : j = 0
  · simp only [place,hj,ite_true,norm_mul,Complex.norm_I,one_mul]
    exact (norm_le_pi_norm _ _).trans (le_add_of_nonneg_left (norm_nonneg x))
  simp only [place,ite_eq_right hj,Complex.norm_real]
  exact ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem Trace.identify (h : Trace (A i) G) (ha : OrderedDensity S A) (hm : Matches S F)
    (hf : Holomorphic F) (x : Events n) (hz : z ∈ tube n) :
    G x z = factors i * F i (place x z) := by
  refine identity (h.holomorphic x)
    (((hf i).comp (place_diff x).differentiableOn fun _ h => place_mem x h).const_mul (factors i))
    (fun t ht => ?_) hz
  rw [h.trace _ _ ht,Function.comp_apply,place_real]
  exact ha.unique (hm.density hf) i (chronological_config x ht)

end Chronos

end TensorOS

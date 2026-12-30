module

public import TensorOS.ScaleContinuation
public import TensorOS.Ward

@[expose] public section

/-!
# Removal of the residual height term in the weak boost identity

The spatial translation derivative from the affine part of the clock
is proportional to the height parameter. The common tempered limit
on this one fixed derivative test makes its contribution vanish.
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
open MeasureTheory JointVacuum
open Boost
open Complex (I)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {G : Chronos.Family r}
  {B : ComponentData.Kernels r} {f : Test n} {u : Times n} {d : Axis}
namespace Ward

lemma trace_formula (g : Chronos.FunctionAt n) (u : Times n) (f : Test n) (s : ℝ) :
    probe g (s • u) f 1 =
      Forward.evaluate (Chronos.wave g) (TimeSections.up u) f s := by
  apply integral_congr_ae
  filter_upwards with x
  have he : Chronos.clock (Forward.point x (s • TimeSections.up u)) =
      stamp (s • u) 1 x := by
    funext j
    simp only [Chronos.clock_point,Pi.smul_apply,Chronos.up_time,stamp,one_mul]
  rw [Chronos.wave,Forward.real_point,he]

lemma limit (h : TimeBoundary A G B) (hu : StrictMono u) (i : Fin n → Index r) (f : Test n) :
    Tendsto (fun s : ℝ => probe (G i) (s • u) f 1) (𝓝[>] 0) (𝓝 (form B i f)) := by
  simp only [trace_formula]
  exact (h i).2 u hu f

lemma shift_scaled (g : Chronos.FunctionAt n) (d : Axis) (u : Times n) (f : Test n) (s : ℝ) :
    probe g (s • u) (shift (drift d n (s • u)) f) 1 =
      s * probe g (s • u) (shift (drift d n u) f) 1 := by
  rw [probe,probe,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [shift_apply,shift_apply,_root_.map_smul,_root_.map_smul,Complex.real_smul,mul_left_comm]

lemma residual (h : TimeBoundary A G B) (hu : StrictMono u) (i : Fin n → Index r)
    (d : Axis) (f : Test n) :
    Tendsto (fun s : ℝ => probe (G i) (s • u) (shift (drift d n (s • u)) f) 1)
      (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using! Complex.continuous_ofReal.continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0)
  simp only [shift_scaled]
  simpa only [zero_mul] using! ht.mul (limit h hu i (shift (drift d n u) f))

lemma rate_add (d : Axis) (f : Test n) :
    Flow.rate (generator d n) f =
      Flow.rate (vertical d n) f + Flow.rate (horizontal d n) f := by
  apply SchwartzMap.ext
  intro x
  simp [Flow.rate_apply,generator]

end Ward

theorem TimeBoundary.ward (h : TimeBoundary A G B) (ha : OrderedDensity S A) (e : E1 S) :
    Ward B := by
  intro n i d
  let c := Ward.coefficient d i
  refine ⟨fun j => -I * c j,fun f hc => ?_⟩
  let u := Chronos.standard n
  have hu : StrictMono u := Chronos.standard_strict n
  have ht := (Ward.limit h hu i (Flow.rate (vertical d n) f)).add
    (Ward.limit h hu i (Flow.rate (horizontal d n) f))
  have hs := (tendsto_finsetSum (Finset.univ : Finset (Indices i))
    (fun j _ => (Ward.limit h hu (reindex i j) f).const_mul (c j))).const_mul (-I)
  have hv := (Ward.residual h hu i d f).const_mul I
  have hr := hs.sub hv
  rw [mul_zero,sub_zero] at hr
  rw [Ward.rate_add,map_add]
  simp only [mul_assoc,← Finset.mul_sum]
  apply tendsto_nhds_unique ht
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hm : StrictMono (s • u) := fun _ _ hij => mul_lt_mul_of_pos_left (hu hij) hs
  exact (Ward.continued e ha (fun j => (h j).1) hm i d hc).symm

theorem TimeBoundary.stable (h : TimeBoundary A G B) (ha : OrderedDensity S A) (e : E1 S) :
    Stable B := Ward.stable (B := B) (h.ward ha e)

end TensorOS

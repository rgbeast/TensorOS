module

public import TensorOS.PointReality

@[expose] public section

/-!
# Ordering real times and removing the chamber restriction

For distinct events, ordered times after a permutation are dense even
when several original times coincide. A linear perturbation by the
individual slot numbers separates the time coordinates.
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
open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F H : AnalyticData.Family r} {B : ComponentData.Kernels r}
variable {x : Events n} {z : ComplexPoints n}

namespace Separated

def apartTimes (x : Events n) := Injective (fun j => x j 0)

theorem apartTimes.order (hx : apartTimes x) :
    ∃ σ : Equiv.Perm (Fin n), rearrange σ x ∈ chronological n := by
  let t := fun j => x j 0
  let σ := Tuple.sort t
  have hh : Injective t := hx
  exact ⟨σ,fun _ _ hij => lt_of_le_of_ne (Tuple.monotone_sort t hij.le)
    (fun he => hij.ne (σ.injective (hh he)))⟩

def drift (x : Events n) (s : ℝ) : Events n := fun j => x j + time (s*j.val)

lemma drift_zero (x : Events n) : drift x 0 = x := by
  funext k
  simp [drift]

lemma drift_cont (x : Events n) : Continuous (drift x) :=
  continuous_pi fun _ => continuous_const.add (time_continuous.comp (continuous_id.mul continuous_const))

theorem drift_apart (x : Events n) : ∀ᶠ s in 𝓝[>] (0:ℝ), apartTimes (drift x s) := by
  unfold apartTimes Injective
  simp only [eventually_all]
  intro i j
  by_cases h : x i 0 = x j 0
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    intro he
    simp only [drift,Pi.add_apply,time_time,h,add_right_inj,mul_right_inj' hs'.ne',
      Nat.cast_inj] at he
    exact Fin.ext he
  · have hc : Continuous (fun s => drift x s i 0 - drift x s j 0) :=
      (((continuous_apply 0).comp (continuous_apply i)).comp (drift_cont x)).sub
        (((continuous_apply 0).comp (continuous_apply j)).comp (drift_cont x))
    have hh := hc.continuousAt (x := 0) |>.eventually_ne
      (show drift x 0 i 0 - drift x 0 j 0 ≠ 0 by rwa [drift_zero,sub_ne_zero])
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with s hs
    exact fun he => (hs (sub_eq_zero.mpr he)).elim

theorem eq_of_times {f g : Events n → ℂ} (hf : ContinuousOn f (clear n))
    (hg : ContinuousOn g (clear n)) (he : ∀ y, apartTimes y → f y = g y) : EqOn f g (clear n) := by
  intro y hy
  have hd : Tendsto (drift y) (𝓝[>] (0:ℝ)) (𝓝 y) := by
    simpa only [drift_zero] using (drift_cont y).continuousAt.tendsto (x := 0) |>.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hm := (clear_open n).mem_nhds hy
  exact tendsto_nhds_unique_of_eventuallyEq ((hf.continuousAt hm).tendsto.comp hd)
    ((hg.continuousAt hm).tendsto.comp hd) ((drift_apart y).mono fun _ h => he _ h)

lemma move_one (a : Point) (x : Events n) : move 1 a x = x + fun _ => a := by
  funext k
  simp [move]

lemma to_positive (hx : x ∈ chronological n) :
    move 1 (time (‖x‖+1)) x ∈ positiveTimes n := by
  rw [move_one]
  refine ⟨chronological_translate hx _,fun j => ?_⟩
  have hh := (norm_le_pi_norm (x j) 0).trans (norm_le_pi_norm x j)
  rw [Real.norm_eq_abs] at hh
  change 0 < x j 0 + time (‖x‖+1) 0
  rw [time_time]
  linarith [(abs_le.mp hh).1]

end Separated

end TensorOS

module

public import TensorOS.MovingCriterion

@[expose] public section

/-!
# Tilting the time axis into a sector of simultaneous escape

A single fixed rotation works for all times and all pairs of tests.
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
open scoped InnerProductSpace
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}
namespace Reverse

abbrev tiltTime := Planes.turn 0 (Real.pi / 4)

lemma tilted_time (s : ℝ) :
    (tiltTime *ᵥ time s) 0 = Real.sqrt 2 / 2 * s := by
  simp [tiltTime,Planes.first,Real.cos_pi_div_four,time]

lemma tilted_space (s : ℝ) (hs : 0 ≤ s) :
    |(tiltTime *ᵥ time s) (0 : Fin 3).succ| = Real.sqrt 2 / 2 * s := by
  rw [tiltTime,Planes.second,Real.sin_pi_div_four]
  simp only [time_time,show time s (0 : Fin 3).succ = 0 from rfl,mul_zero,zero_sub,
    abs_neg,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 2 / 2 * s)]

lemma tilted_bound (s : ℝ) (hs : 0 ≤ s) :
    ‖tiltTime *ᵥ time s‖ ≤ 2 * (tiltTime *ᵥ time s) 0 := by
  rw [tilted_time]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  have hh : 0 ≤ Real.sqrt 2 / 2 * s := by positivity
  cases i using Fin.cases with
  | zero => rw [tilted_time,abs_of_nonneg hh]; linarith
  | succ i =>
    by_cases hi : i = 0
    · rw [hi,tilted_space s hs]; linarith
    rw [tiltTime,Planes.rest hi]
    simp only [time,Fin.succ_ne_zero,ite_false,abs_zero]
    positivity

theorem time_limit (h : SectorData r) {m : ℕ}
    (i : Fin n → Index r) (j : Fin m → Index r)
    {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) (ht : Tendsto s atTop atTop)
    {f : ZeroTest n} {g : ZeroTest m} {a : ℕ → ZeroTest (n+m)}
    (ha : ∀ k, Compatible f g (time (s k)) (a k)) :
    Tendsto (fun k => h.S (Fin.append i j) (a k)) atTop
      (𝓝 (h.S i f * h.S j g)) := by
  have hu : Tendsto (fun k => Real.sqrt 2 / 2 * s k) atTop atTop := by
    refine tendsto_atTop.2 fun R => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (R / (Real.sqrt 2 / 2)))] with k hk
    exact (div_le_iff₀' (by positivity : 0 < Real.sqrt 2 / 2)).mp hk
  apply rotated_limit h i j (t := fun k => time (s k)) (Planes.proper 0 (Real.pi / 4))
    (fun k => tilted_bound _ (hs k)) _ _ ha
  · exact hu.congr' (Eventually.of_forall fun k => (tilted_time _).symm)
  · exact tendsto_atTop_mono (fun k =>
      (tilted_space _ (hs k)).symm.le.trans (space_le _ _)) hu

end Reverse

end TensorOS

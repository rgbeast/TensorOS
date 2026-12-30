module

public import TensorOS.ClockDisk

@[expose] public section

/-!
# Joining two reflected ordered clocks with arbitrary word lengths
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
namespace PositiveClock
open Complex (I)
open Metric
open Newton (disk asComplex)
open Sites
variable {n m : ℕ} {z : Fin n → ℂ} {w : Fin m → ℂ}
open JointVacuum (join_order)
open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
    {i : Fin n → Index r} {j : Fin m → Index r} {x : Events n} {y : Events m}

def pair (z : Fin n → ℂ) (w : Fin m → ℂ) := joined (-z) w

lemma join_cont {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Fin n → Y} {q : X → Fin m → Y} (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun t => joined (p t) (q t)) := by
  apply continuous_pi
  intro k
  cases k using Fin.addCases with
  | left a => simpa [joined,join_order,Function.comp_def] using (continuous_apply a.rev).comp hp
  | right b => simpa [joined,join_order,Function.comp_def] using (continuous_apply b).comp hq

lemma pair_diff : Differentiable ℂ (Function.uncurry (@pair n m)) := by
  apply differentiable_pi.mpr
  intro k
  cases k using Fin.addCases <;> simp [Function.uncurry,pair,joined,join_order] <;> fun_prop

lemma pair_time (x : Events n) (y : Events m) (z : Fin n → ℂ) (w : Fin m → ℂ) :
    (fun k => (pair z w k).re) =
      fun k => glue (config x (fun k => (z k).re)) (config y (fun k => (w k).re)) k 0 := by
  funext k
  cases k using Fin.addCases <;> simp [pair,joined,glue,join_order,config]

lemma pair_mem (hz : z ∈ window n) (hw : w ∈ window m) :
    pair z w ∈ Chronos.tube (n+m) := by
  show StrictMono fun k => (pair z w k).re
  rw [pair_time (0 : Events n) (0 : Events m)]
  exact glue_ordered (positiveConfig hz 0) (positiveConfig hw 0)

lemma pair_real (t : Fin n → ℝ) (u : Fin m → ℝ) :
    pair (asComplex t) (asComplex u) = asComplex (joined (-t) u) := by
  funext k
  cases k using Fin.addCases <;> simp [pair,joined,join_order,asComplex]

lemma pair_config (x : Events n) (y : Events m) (t : Fin n → ℝ) (u : Fin m → ℝ) :
    config (joined x y) (joined (-t) u) = glue (config x t) (config y u) := by
  have hn (s : ℝ) : time (-s) = -time s := by simpa using time_sub 0 s
  funext k
  cases k using Fin.addCases <;> simp [joined,join_order,glue,config,hn]

def kernel (A : Schwinger r) (i : Fin n → Index r) (j : Fin m → Index r)
    (x : Events n) (y : Events m) (z : Fin n → ℂ) (w : Fin m → ℂ) : ℂ :=
  parity i * Chronos.extension A (joined i j) (joined x y) (pair z w)

theorem kernel_real (h : OrderedDensity S A) (et : E1a S) (e : E2 S)
    (i : Fin n → Index r) (j : Fin m → Index r) (x : Events n) (y : Events m)
    {t : Fin n → ℝ} {u : Fin m → ℝ} (ht : asComplex t ∈ window n) (hu : asComplex u ∈ window m) :
    kernel A i j x y (asComplex t) (asComplex u) =
      parity i * A (joined i j) (glue (config x t) (config y u)) := by
  have hm := pair_mem ht hu
  rw [pair_real,Chronos.real_tube] at hm
  rw [kernel,pair_real,(Chronos.qualitative h et e _).trace _ _ hm,pair_config]

end PositiveClock

end TensorOS

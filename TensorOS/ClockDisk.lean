module

public import TensorOS.NarrowStrip
public import TensorOS.TemporalTrace

@[expose] public section

/-!
# Holomorphic disks through any ordered positive complex time configuration

Real samples stay on the positive real chamber. The compact closed
disk stays in the open domain, even at arbitrarily large imaginary times.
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

def window (n : ℕ) := {z : Fin n → ℂ | z ∈ Chronos.tube n ∧ ∀ j, 0 < (z j).re}

lemma window_open (n : ℕ) : IsOpen (window n) := by
  change IsOpen (Chronos.tube n ∩ {z : Fin n → ℂ | ∀ j, 0 < (z j).re})
  rw [ofPred_forall]
  exact (Chronos.tube_open _).inter (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply i)))

lemma positiveConfig (hz : z ∈ window n) (x : Events n) :
    config x (fun i => (z i).re) ∈ positiveTimes n := by
  simp only [positiveTimes,chronological,Set.mem_ofPred_eq,config_time]
  exact hz

lemma window_bar (hz : z ∈ window n) : conj ∘ z ∈ window n := by
  simpa only [window,Chronos.tube,Set.mem_ofPred_eq,Function.comp_apply,Complex.conj_re] using hz

lemma strip (hz : z ∈ window n) :
    ∃ δ > 0, ∀ u : ℂ, |u.im| < δ → Chronos.through z u ∈ window n := by
  have hs : Chronos.through z (0:ℂ) ∈ window n := by
    simpa [window,Chronos.tube,Chronos.through] using hz
  have ho := (window_open n).preimage (Chronos.through_differentiable z).continuous
  obtain ⟨δ,hδ,hm⟩ := Metric.isOpen_iff.mp ho 0 hs
  refine ⟨δ,hδ,fun u hu => ?_⟩
  have hk : (u.im:ℂ)*I ∈ ball (0:ℂ) δ := by simpa [mem_ball_zero_iff] using hu
  have h : Chronos.through z ((u.im:ℂ)*I) ∈ window n := hm hk
  simpa [window,Chronos.tube,Chronos.through] using h

structure Chart (z : Fin n → ℂ) where
  place : ℂ → Fin n → ℂ
  stop : ℂ
  inside : stop ∈ disk
  endpoint : place stop = z
  diff : ∀ u ∈ closedBall 0 1, DifferentiableAt ℂ place u
  contained : ∀ u ∈ closedBall 0 1, place u ∈ window n
  real : ∀ j, place (Hardy.a j) = asComplex (fun i => (place (Hardy.a j) i).re)

theorem chart (hz : z ∈ window n) : Nonempty (Chart z) := by
  obtain ⟨δ,hδ,hm⟩ := strip hz
  obtain ⟨p⟩ := DiskGram.narrow hδ
  refine ⟨⟨Chronos.through z ∘ p.path,p.stop,p.inside,?_,fun u hu =>
    (Chronos.through_differentiable z _).comp _ (p.diff u hu),
    fun u hu => hm _ (p.width u hu),?_⟩⟩
  · rw [Function.comp_apply,p.end_path,Chronos.through_one]
  · intro j
    funext i
    apply Complex.ext <;> simp [asComplex,Chronos.through,p.nodes]

lemma Chart.conjugate (p : Chart z) : p.place (conj p.stop) = conj ∘ z := by
  funext i
  have hd : DifferentiableOn ℂ (fun u => p.place u i) disk :=
    fun u hu => (differentiableAt_pi.mp (p.diff u (ball_subset_closedBall hu)) i).differentiableWithinAt
  have he (j : ℕ) : conj (p.place (Hardy.a j) i) = p.place (Hardy.a j) i := by
    rw [p.real j]
    exact Complex.conj_ofReal _
  simpa only [p.endpoint,Function.comp_apply] using DiskGram.reflect hd he p.inside

end PositiveClock

end TensorOS

module

public import TensorOS.ClockStates

@[expose] public section

/-!
# Joint spatial continuity and strong holomorphy of the mixed time states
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
lemma VectorLimits.gram_continuousAt {X H : Type} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : X → H} {x : X}
    (hc : ContinuousAt (fun t : X × X => ⟪v t.1,v t.2⟫_ℂ) (x,x)) : ContinuousAt v x := by
  let K (a b : X) := (⟪v a,v b⟫_ℂ).re
  have hk : ContinuousAt (fun t : X × X => K t.1 t.2) (x,x) :=
    Complex.continuous_re.continuousAt.comp hc
  have ha : ContinuousAt (fun y => Real.sqrt (K y y - 2*K y x + K x x)) x :=
    (((hk.comp (f := fun y => (y,y)) (continuousAt_id.prodMk continuousAt_id)).sub
      (continuousAt_const.mul (hk.comp (f := fun y => (y,x)) (continuousAt_id.prodMk continuousAt_const)))).add
        continuousAt_const).sqrt
  have ht := ha.tendsto
  rw [show K x x - 2*K x x + K x x = 0 by ring,Real.sqrt_zero] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine ht.congr' ?_
  filter_upwards with y
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),norm_sub_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rfl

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
variable (i : Fin n → Index r) (x : Events n)
    (h : OrderedDensity S A) (et : E1a S) (e : E2 S)

def stateAt (i : Fin n → Index r) (e : E2 S) (p : Events n × (Fin n → ℂ)) :=
  ket i p.1 e p.2

include h et

theorem state_continuous (hz : z ∈ window n) : ContinuousAt (stateAt i e) (x,z) := by
  let P (t : (Events n × (Fin n → ℂ)) × (Events n × (Fin n → ℂ))) := (joined t.1.1 t.2.1, pair (conj ∘ t.1.2) t.2.2)
  have hp : Continuous P := by
    have hj : Continuous (fun t : (Events n × (Fin n → ℂ)) × (Events n × (Fin n → ℂ)) => joined t.1.1 t.2.1) :=
      join_cont (by fun_prop) (by fun_prop)
    exact hj.prodMk (pair_diff.continuous.comp
      ((continuous_pi fun a => Complex.continuous_conj.comp
        ((continuous_apply a).comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_snd.comp continuous_snd)))
  have hc := (Chronos.qualitative h et e (joined i i)).continuous
    (joined x x) _ (pair_mem (window_bar hz) hz)
  apply VectorLimits.gram_continuousAt
  refine (continuousAt_const (y := parity i) |>.mul
    (hc.comp (f := P) (x := ((x,z),(x,z))) hp.continuousAt)).congr ?_
  have hu := (window_open n).preimage (continuous_snd (X := Events n))
  filter_upwards [(hu.prod hu).mem_nhds (x := ((x,z),(x,z))) ⟨hz,hz⟩] with t ht
  exact (ket_inner _ _ _ _ h et e ht.1 ht.2).symm

theorem ket_holomorphic : DifferentiableOn ℂ (ket i x e) (window n) := by
  apply VectorLimits.gram_differentiable (window_open n)
  · intro z hz
    exact ((state_continuous i x h et e hz).comp (f := fun z => (x,z))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  · intro z hz
    apply DifferentiableOn.congr (f := kernel A i i x x (conj ∘ z)) _ (fun _ hw =>
      ket_inner _ _ _ _ h et e hz hw)
    intro w hw
    exact ((kernel_diff i i x x h et e (window_bar hz) hw).comp w
      (f := fun v => (conj ∘ z,v))
      (differentiableAt_const _ |>.prodMk differentiableAt_id)).differentiableWithinAt

end PositiveClock

end TensorOS

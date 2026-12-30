module

public import TensorOS.AnalyticTranslations
public import TensorOS.RealPositivity

@[expose] public section

/-!
# Reflection reality in the positive chamber

Hermiticity against the empty packet first gives the conjugation law
for compact probes in this chamber. The ordering reversal is removed
by E3 and the pointwise conclusion follows by testing on the open set.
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

lemma theta_volume (n : ℕ) : MeasurePreserving (@theta n) :=
  volume_preserving_pi (α' := fun _ => Point) (β' := fun _ => Point)
    (f := fun _ => reflect) (fun _ => reflect_volume)

lemma theta_integral (f : Events n → ℂ) : (∫ x, f (theta x)) = ∫ x, f x :=
  (theta_volume n).integral_comp (JointVacuum.onEach reflect n).toHomeomorph.measurableEmbedding f

lemma theta_clear (n : ℕ) : MapsTo theta (clear n) (clear n) :=
  fun _ hx => reflect.injective.comp hx

lemma theta_cont (n : ℕ) : Continuous (@theta n) := (JointVacuum.onEach reflect n).continuous

namespace FullDensity
variable {D : Schwinger r}

lemma reflected_mean (h : FullDensity S D) (e : E2 S) (e₃ : E3 S) (i : Fin n → Index r)
    (f : ZeroTest n) (hs : tsupport ⇑f.val ⊆ positiveTimes n) :
    S i f = ∫ x, (parity i * conj (D i (theta x))) * f.val x := by
  let a : Packet r := ⟨n,i,f.val,hs⟩
  have he : parity i * S (i ∘ Fin.rev) (leftTest a) = conj (S i f) := e.left_mean a
  rw [h.pair] at he
  rw [← (rearrange_volume Fin.revPerm).integral_comp
    (rearrange Fin.revPerm).toHomeomorph.measurableEmbedding,← theta_integral] at he
  apply (starRingEnd ℂ).injective
  rw [← he,← integral_conj,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hh : (leftTest a).val (rearrange Fin.revPerm (theta y)) = conj (f.val y) := by
    rw [leftTest_apply]
    change conj (f.val (fun j => reflect (reflect (y j.rev.rev)))) = _
    simp
  rw [hh,map_mul,map_mul,parity_conj,starRingEnd_self_apply,mul_assoc]
  by_cases hy : f.val y = 0
  · simp [hy]
  have hc : Injective y := chronological_injective (hs (subset_tsupport _ hy)).1
  rw [show D (i ∘ Fin.rev) (rearrange Fin.revPerm (theta y)) =
        D i (theta y) from h.permuted e₃ Fin.revPerm i (theta_clear _ hc)]

theorem reality_positive (h : FullDensity S D) (e : E2 S) (e₃ : E3 S) (i : Fin n → Index r)
    (hx : x ∈ positiveTimes n) :
    conj (D i x) = parity i * D i (theta x) := by
  have hu : positiveTimes n ⊆ clear n := fun _ hy => chronological_injective hy.1
  have hc := (h.moderate i).continuous
  have hd : ContinuousOn (fun y => parity i * conj (D i (theta y)))
      (positiveTimes n) := continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn
        (hc.comp (theta_cont n).continuousOn (fun _ hy => theta_clear _ (hu hy))))
  have he := TensorOS.recover (positiveTimes_open _) (fun _ hy => hu hy) (hc.mono hu) hd
    (fun f _ hs => (h.pair i f).symm.trans (h.reflected_mean e e₃ i f hs)) hx
  rw [he,map_mul,parity_conj,starRingEnd_self_apply]

end FullDensity

end TensorOS

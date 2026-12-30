module

public import TensorOS.Packets

@[expose] public section

/-!
# Product measure and reflected packets

Time reflection, reversal and concatenation together send the product
Lebesgue measure to the measure on all events. This also covers an empty
block on either side.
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
open JointVacuum (join_order)
variable {n m : ℕ}

lemma reflect_volume : MeasurePreserving reflect := by
  change MeasurePreserving (fun x : Point => fun i => if i = 0 then -x i else x i)
  apply volume_preserving_pi (α' := fun _ => ℝ) (β' := fun _ => ℝ)
    (f := fun i (x : ℝ) => if i = (0:Fin 4) then -x else x)
  intro i
  by_cases hi : i = 0
  · simpa only [hi,ite_true] using! Measure.measurePreserving_neg (volume : Measure ℝ)
  · simpa only [hi,ite_false] using! MeasurePreserving.id (volume : Measure ℝ)

lemma glue_box (s : Fin (n+m) → Set Point) :
    (seam n m) ⁻¹' Set.pi univ s =
      Set.pi univ (fun i : Fin n => reflect ⁻¹' s (Fin.castAdd m i.rev)) ×ˢ
        Set.pi univ (fun j : Fin m => s (Fin.natAdd n j)) := by
  ext p
  simp only [mem_preimage,mem_univ_pi,mem_prod]
  change (∀ k, glue p.1 p.2 k ∈ s k) ↔ _
  rw [glue,join_order]
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd m i.rev),
      fun j => by simpa using h (Fin.natAdd n j)⟩
  · rintro ⟨a,b⟩ k
    cases k using Fin.addCases with
    | left i => simpa using a i.rev
    | right i => simpa using b i

theorem seam_volume (n m : ℕ) : MeasurePreserving (seam n m) := by
  have hm := (seam n m).measurable
  refine ⟨hm,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), glue_box]
  change ((volume : Measure (Events n)).prod (volume : Measure (Events m))) (_ ×ˢ _) = _
  rw [Measure.prod_prod, volume_pi_pi, volume_pi_pi, Fin.prod_univ_add]
  refine congrArg (· * _) ?_
  have he (j : Fin n) :
      volume (reflect ⁻¹' s (Fin.castAdd m j)) = volume (s (Fin.castAdd m j)) :=
    reflect_volume.measure_preimage (hs _).nullMeasurableSet
  simp_rw [he]
  exact Equiv.prod_comp Fin.revPerm (fun i => volume (s (Fin.castAdd m i)))

lemma reflected_compact {f : Test n} {g : Test m}
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    HasCompactSupport ⇑(reflectedProduct f g) := by
  apply ((hf.prod hg).image (seam n m).continuous).of_isClosed_subset (isClosed_tsupport _)
  intro z hz
  exact ⟨(first n m z,second n m z), reflected_support hz, glue_first_second z⟩

lemma integral_reflected (f : Test n) (g : Test m) :
    (∫ z, reflectedProduct f g z) = conj (∫ x, f x) * (∫ y, g y) := by
  rw [← (seam_volume n m).integral_comp (seam n m).measurableEmbedding, ← integral_conj]
  refine (integral_congr_ae ?_).trans (integral_prod_mul (fun x => conj (f x)) g)
  filter_upwards with xy
  change reflectedProduct f g (glue xy.1 xy.2) = _
  rw [reflected_apply, first_glue, second_glue]

lemma integral_norm_reflected (f : Test n) (g : Test m) :
    (∫ z, ‖reflectedProduct f g z‖) = (∫ x, ‖f x‖) * (∫ y, ‖g y‖) := by
  rw [← (seam_volume n m).integral_comp (seam n m).measurableEmbedding]
  refine (integral_congr_ae ?_).trans (integral_prod_mul (fun x => ‖f x‖) (fun y => ‖g y‖))
  filter_upwards with xy
  change ‖reflectedProduct f g (glue xy.1 xy.2)‖ = _
  rw [reflected_apply, first_glue, second_glue, norm_mul, RCLike.norm_conj]

end TensorOS

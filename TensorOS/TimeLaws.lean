module

public import TensorOS.TimeEvolution
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

/-!
# Positive self-adjoint contractions on the Euclidean space
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.E2

open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
variable {s t μ : ℝ} (e : E2 S) (et : E1a S)

theorem heat_ext {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {U V : e.Space →L[ℂ] H} (h : ∀ a, U (e.vector a) = V (e.vector a)) : U = V := by
  apply ContinuousLinearMap.ext_on e.reflectionSpace.total
  rintro _ ⟨a,rfl⟩
  exact h a

theorem heat_zero (v : e.Space) : e.heat et 0 v = v := by
  have h : e.heat et 0 = ContinuousLinearMap.id ℂ _ := by
    apply e.heat_ext
    intro a
    rw [e.heat_vector et _ le_rfl,Packet.later_zero]
    rfl
  rw [h]
  rfl

theorem heat_add (hs : 0 ≤ s) (ht : 0 ≤ t) (v : e.Space) :
    e.heat et (s+t) v = e.heat et s (e.heat et t v) := by
  have h : e.heat et (s+t) = (e.heat et s).comp (e.heat et t) := by
    apply e.heat_ext
    intro a
    rw [ContinuousLinearMap.comp_apply,e.heat_vector et _ (add_nonneg hs ht),
      e.heat_vector et _ ht,e.heat_vector et _ hs,Packet.later_add]
  exact DFunLike.congr_fun h v

theorem heat_adjoint (hs : 0 ≤ s) :
    ContinuousLinearMap.adjoint (e.heat et s) = e.heat et s := by
  apply e.heat_ext
  intro b
  apply sub_eq_zero.mp
  apply e.reflectionSpace.total.test
  intro a
  change ⟪e.vector a,_⟫_ℂ = _
  rw [inner_sub_right,ContinuousLinearMap.adjoint_inner_right,
    e.heat_vector et _ hs,e.heat_vector et _ hs,e.gram,e.gram,sub_eq_zero]
  simpa only [Packet.later_zero,add_zero] using a.combine_time b et s 0 hs le_rfl

theorem heat_symmetric (hs : 0 ≤ s) (u v : e.Space) :
    ⟪e.heat et s u,v⟫_ℂ = ⟪u,e.heat et s v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,e.heat_adjoint et hs]

theorem heat_square (hs : 0 ≤ s) (u v : e.Space) :
    ⟪e.heat et (s/2) u,e.heat et (s/2) v⟫_ℂ = ⟪u,e.heat et s v⟫_ℂ := by
  have ht := div_nonneg hs zero_le_two
  rw [e.heat_symmetric et ht,← e.heat_add et ht ht,add_halves]

theorem heat_positive (hs : 0 ≤ s) : (e.heat et s).IsPositive := by
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨e.heat_adjoint et hs,?_⟩
  intro x
  change 0 ≤ (⟪e.heat et s x,x⟫_ℂ).re
  rw [e.heat_symmetric et hs,← e.heat_square et hs]
  exact inner_self_nonneg (𝕜 := ℂ)

theorem heat_omega (hs : 0 ≤ s) : e.heat et s e.omega = e.omega := by
  rw [omega,e.heat_vector et _ hs]
  rfl

theorem heat_state (h : OrderedDensity S A) (a : Word r) (hs : 0 ≤ s) :
    e.heat et s (e.state a) = e.state (a.later s hs) := by
  have hl := ((e.heat et s).continuous.tendsto _).comp (e.state_limit h a.approximation)
  refine tendsto_nhds_unique (hl.congr' ?_)
    (e.state_limit h (a.approximation.shift (time s) (by rwa [time_time])))
  filter_upwards with k
  exact e.heat_vector et _ hs

theorem heat_spatial (d : Space3) (hs : 0 ≤ s) (v : e.Space) :
    e.heat et s (e.spatial et d v) = e.spatial et d (e.heat et s v) := by
  let T := (e.spatial et d).toLinearIsometry.toContinuousLinearMap
  have h : (e.heat et s).comp T = T.comp (e.heat et s) := by
    apply e.heat_ext
    intro a
    change e.heat et s (e.spatial et d (e.vector a)) =
      e.spatial et d (e.heat et s (e.vector a))
    rw [e.spatial_vector,e.heat_vector et _ hs,e.heat_vector et _ hs,e.spatial_vector]
    have he : shiftTest (time s) (shiftTest (step d) a.test) =
        shiftTest (step d) (shiftTest (time s) a.test) := by
      apply SchwartzMap.ext
      intro x
      change a.test (x - (fun _ => time s) - fun _ => step d) =
        a.test (x - (fun _ => step d) - fun _ => time s)
      rw [sub_right_comm]
    unfold Packet.across Packet.later Packet.shift
    congr 2
  exact DFunLike.congr_fun h v

end TensorOS.E2

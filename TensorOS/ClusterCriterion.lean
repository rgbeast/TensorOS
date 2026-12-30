module

public import TensorOS.TimeVacuum

@[expose] public section

/-!
# Equivalence of full spatial clustering and the diagonal packet condition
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
variable {s t μ : ℝ}

theorem TimeSmall.moving (c : TimeSmall S s) (u : Normalized S) (et : E1a S) (e : E2 S)
    (hs : 0 < s) (h : OrderedDensity S A) (b : Word r) (d : ℕ → Space3)
    {t : ℕ → ℝ} (h₀ : ∀ k, 0 ≤ t k) (ht : Tendsto t atTop atTop) :
    Tendsto (fun k => e.state ((b.later (t k) (h₀ k)).across (d k))) atTop
      (𝓝 (A b.labels b.config • e.omega)) := by
  let w := A b.labels b.config • e.omega
  have he (x : Space3) : e.spatial et x w = w := by
    simp only [w,map_smul,e.spatial_omega]
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply (tendsto_iff_dist_tendsto_zero.mp (c.strong u et e hs h b h₀ ht)).congr'
  filter_upwards with k
  rw [← e.spatial_state et h]
  change dist _ w = dist _ w
  exact ((e.spatial et (d k)).isometry.dist_eq _ w).symm.trans (by rw [he])

theorem TimeSmall.cluster (c : TimeSmall S s) (u : Normalized S)
    (v : E1 S) (e : E2 S) (p : E3 S) (hs : 0 < s) : E4 S := by
  have h := e.ordered u v
  apply (mixed_iff u v e p h).mp
  intro a b d _ t h₀ ht
  have hl := (tendsto_const_nhds (x := e.state a)).inner (𝕜 := ℂ)
    (c.moving u v.translation e hs h b d h₀ ht)
  rw [inner_smul_right,← inner_conj_symm _ e.omega,e.state_mean h,mul_comm] at hl
  apply hl.congr'
  filter_upwards with k
  exact e.point_inner h _ _

theorem timeSmall_iff (u : Normalized S) (v : E1 S) (e : E2 S) (p : E3 S) (hs : 0 < s) :
    TimeSmall S s ↔ E4 S :=
  ⟨fun c => c.cluster u v e p hs,fun c => c.small u v e p hs⟩

end TensorOS

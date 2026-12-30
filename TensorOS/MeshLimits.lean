module

public import TensorOS.RationalMesh

@[expose] public section

/-!
# Concentration along moving rational centers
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

open Sampling (square_inside square_compact)
open Metric

namespace RealDiagonal.Mesh
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
variable {n : ℕ} (t : Target n)

def approx (k : ℕ) : Target n :=
  if hd : 0 < snap k (spacing t) then
    ⟨(fun j μ => snap k (x t j μ), snap k (spacing t)), hd,
      (snap_le _ _).trans t.property.2.1, snap_safe t.property.2.2 k⟩
  else t

lemma positive_snap : ∀ᶠ k in atTop, 0 < snap k (spacing t) :=
  (snap_limit (spacing t)).eventually (lt_mem_nhds t.property.1)

theorem approx_mem : ∀ᶠ k in atTop, approx t k ∈ level k n := by
  have hall : ∀ᶠ k in atTop, ∀ j μ, snap k (x t j μ) ∈ nodes k :=
    eventually_all.mpr fun j => eventually_all.mpr fun μ => snap_mem _
  filter_upwards [positive_snap t,hall,snap_mem (spacing t)] with k hk hx hd
  rw [approx,dite_eq_left hk]
  exact ⟨hx,hd⟩

theorem approx_limit : Tendsto (approx t) atTop (𝓝 t) := by
  have hx : Tendsto (fun k j μ => snap k (x t j μ)) atTop (𝓝 (x t)) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun μ => snap_limit _
  apply tendsto_subtype_rng.mpr
  apply (hx.prodMk_nhds (snap_limit (spacing t))).congr'
  filter_upwards [positive_snap t] with k hk
  rw [approx,dite_eq_left hk]

variable (P : ProbeFamily)

/-- The probe shape may vary arbitrarily over the moving centers. -/
lemma concentrates : Concentrates atTop (fun k => P.f (approx t k) k) (x t) := by
  refine ⟨fun k => P.normalized _ _,fun U hU => ?_⟩
  obtain ⟨d,hd,h⟩ := nhds_basis_closedBall.mem_iff.mp hU
  have hx : Tendsto (fun k => x (approx t k)) atTop (𝓝 (x t)) :=
    (continuous_fst.tendsto t.val).comp (tendsto_subtype_rng.mp (approx_limit t))
  have hm : Tendsto (fun k : ℕ => 1 / ((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hx.eventually (closedBall_mem_nhds _ (half_pos hd)),
    hm.eventually (ge_mem_nhds (half_pos hd))] with k hk hm'
  intro y hy
  apply h
  have hs := P.support (approx t k) k hy
  rw [mem_closedBall] at hs ⊢
  apply (dist_triangle y (x (approx t k)) (x t)).trans
  exact (add_le_add (hs.trans ((min_le_right _ _).trans hm')) hk).trans_eq (add_halves d)

theorem reading_limit (h : OrderedDensity S A) (i : Fin n → Index r) :
    Tendsto (fun k => readings P S i (approx t k) k) atTop (𝓝 (diagonal A i t)) := by
  have hh := ((concentrates t P).pair (concentrates t P)).integral (chronological_open _)
    (glue_ordered (inside t) (inside t)) (h.continuous (joined i i))
  refine hh.norm.congr' ?_
  filter_upwards with k
  exact congrArg norm (h.pairing _ (P.test (approx t k) k)
    (square_compact _) (square_inside _)).symm

end RealDiagonal.Mesh
end TensorOS

module

public import TensorOS.TimeNorm

@[expose] public section

/-!
# Transporting time translations and their spectral tests to a closed sector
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

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {U : e.Space →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

theorem heat_intertwines (hs : 0 ≤ s)
    (h : ∀ a, U (e.vector (a.later s hs)) = T (U (e.vector a))) (v : e.Space) :
    U (e.heat et s v) = T (U v) := by
  have hh : U.toContinuousLinearMap.comp (e.heat et s) = T.comp U.toContinuousLinearMap := by
    apply e.heat_ext
    intro a
    rw [ContinuousLinearMap.comp_apply,e.heat_vector et _ hs]
    exact h a
  exact DFunLike.congr_fun hh v

def SimpleOn (W : Submodule ℂ H) (Ω : H) (T : H →L[ℂ] H) :=
  ∀ w ∈ W, T w = w → w = ⟪Ω,w⟫_ℂ • Ω

def BoundOn (W : Submodule ℂ H) (Ω : H) (T : H →L[ℂ] H) (a : ℝ) :=
  ∀ w ∈ W, ⟪Ω,w⟫_ℂ = 0 → ‖T w‖^2 ≤ a * ‖w‖^2

variable {Ω : H} {W : Submodule ℂ H}

theorem simpleOn_iff (hW : LinearMap.range U.toLinearMap = W) (ho : U e.omega = Ω)
    (ht : ∀ v, U (e.heat et s v) = T (U v)) (hs : 0 < s) :
    SimpleOn W Ω T ↔ e.fixed et = e.vacuum := by
  rw [e.one_time et hs,← hW,← ho]
  constructor
  · intro h v hv
    apply U.injective
    rw [map_smul]
    simpa only [U.inner_map_map] using h (U v) ⟨v,rfl⟩ ((ht v).symm.trans (congrArg U hv))
  rintro h _ ⟨v,rfl⟩ hv
  change T (U v) = U v at hv
  change U v = ⟪U e.omega,U v⟫_ℂ • U e.omega
  rw [U.inner_map_map,← map_smul]
  exact congrArg U (h v (U.injective ((ht v).trans hv)))

theorem boundOn_iff (hW : LinearMap.range U.toLinearMap = W) (ho : U e.omega = Ω)
    (ht : ∀ v, U (e.heat et (s/2) v) = T (U v)) (hs : 0 < s) (u : Normalized S) :
    BoundOn W Ω T (Real.exp (-(s*μ))) ↔ e.Suppression et s μ := by
  rw [← hW,← ho]
  constructor
  · intro h v
    have hv : ⟪e.omega,e.omega⟫_ℂ = 1 := (e.packet_mean (emptyPacket r)).trans (u _ _)
    have hz : ⟪U e.omega,U (e.residual et 0 v)⟫_ℂ = 0 := by
      rw [U.inner_map_map,residual_apply,e.heat_zero,inner_sub_right,inner_smul_right,
        hv,mul_one,sub_self]
    have hh := h (U (e.residual et 0 v)) ⟨_,rfl⟩ hz
    rw [← ht,e.heat_residual et (half_pos hs).le le_rfl,add_zero,U.norm_map,U.norm_map] at hh
    exact hh
  rintro h _ ⟨v,rfl⟩ hv
  change ⟪U e.omega,U v⟫_ℂ = 0 at hv
  rw [U.inner_map_map] at hv
  change ‖T (U v)‖^2 ≤ _ * ‖U v‖^2
  rw [← ht,U.norm_map,U.norm_map]
  simpa only [residual_apply,hv,zero_smul,sub_zero,e.heat_zero] using h v

end TensorOS.E2

namespace TensorOS.Physical

open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {B : Kernels r}
variable (b : Boundary S B) (e : E2 S) (h : WightmanAxioms B) (et : E1a S)
variable {s : ℝ}

theorem heat_intertwines (hs : 0 ≤ s) (v : e.Space) :
    unitary b e h (e.heat et s v) =
      h.reconstruct.data.heat s (unitary b e h v) :=
  e.heat_intertwines et (U := (unitary b e h).toLinearIsometry)
    (T := h.reconstruct.data.heat s) hs (fun a => packet_heat b e h et a hs) v

end TensorOS.Physical

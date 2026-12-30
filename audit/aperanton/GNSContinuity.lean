module

public import GNSProduct

@[expose] public section

/-!
# Joint Poincaré continuity from the mixed packets, without clustering
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ClaySpecSmearedField4D Aperanton.LatticeGaugeModel4D
open Aperanton.OSGlobalPoincareGroupLaw4D Aperanton.OSRealTime
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open TensorWightman TensorWightman.QFT TensorOS TensorOS.CompactOS
open TensorWightman.QFT.Scalar.TimeFirst (Test Events square spaceSq transport)
open TensorWightman.QFT.Fields (Index)
open TensorWightman.QFT.ComponentData (Indices reindex Kernels Kinematics)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace AperantonAudit

variable {n m : ℕ} {Tag : Type} {ρ : Tag → ℕ}
  {S : ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {M : ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {θ : FullChannelIdx4D → ℝ} {σ : Index ρ → FullChannelIdx4D}
  (A : MCTensorSO4System S M θ)
  (r : ∀ n (a : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
    M n a (offDiagO4N n thetaMat4D F) = ((∏ j, θ (a j) : ℝ) : ℂ) * M n a F)

open TensorOS.Cartesian
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open TensorWightman.QFT.JointVacuum (JointTest cross join_order)
open TensorWightman.QFT.Scalar.TimeFirst (conjTensorProduct pull)
open TensorWightman.QFT.ComponentData (TestPacket mixed WightmanAxioms)
open TensorOS.Separated
namespace AllSectors.GNS
variable {X : Distributions (rank A)} {B : Kernels (rank A)}
  (e : @Eq (CompactOS.Data (rank A)) (CompactOS.restrict X) (arrays A))

open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.LorentzForwardTube4D
open Aperanton.OffDiagTimeGap
open Aperanton.L1Translates (trS)
open TensorWightman.QFT.Wightman.Multiplet (multiplier)
open Complex (I)
open TensorWightman.Profile
open TensorWightman.QFT.Reconstruction (Frame)
open TensorWightman.QFT.Scalar.TimeFirst (front matrix ProperMatrix Mat)
open TensorWightman.QFT.JointVacuum (act)
open TensorWightman.QFT.TensorLabels (coefficient)

theorem action_dist (g : PoincareProper4D) (v w : H A r) :
    dist (action A r g v) (action A r g w) = dist v w := by
  rw [dist_eq_norm,← map_sub,dist_eq_norm]
  have he := (laws A r).2.2.2.1 g (unitary A r (v-w)) (unitary A r (v-w))
  rw [evaluate,LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map] at he
  exact (sq_eq_sq₀ (norm_nonneg (action A r g (v-w))) (norm_nonneg (v-w))).mp
      (by rw [← inner_self_eq_norm_sq (𝕜 := ℂ),he,inner_self_eq_norm_sq])

variable {Z : Type*} [TopologicalSpace Z]

theorem jointly {g : Z → Frame} (hg : Continuous g) {v : Z → H A r} (hv : Continuous v) :
    Continuous (fun z => action A r (frames (g z)) (v z)) := by
  have ht (w : H A r) (hw : w ∈ Submodule.span ℂ (range (elementary A r))) :
      Continuous (fun z => action A r (frames (g z)) w) := by
    refine TensorWightman.span_induction
      (p := fun x => Continuous (fun z => action A r (frames (g z)) x)) hw ?_ ?_ ?_ ?_
    · rintro _ ⟨p,rfl⟩
      exact (elementary_continuous A r p).comp hg
    · simp only [map_zero]
      exact continuous_const
    · intro x y hx hy
      simp only [map_add]
      exact hx.add hy
    · intro c x hx
      simp only [map_smul]
      exact (continuous_const (y := c)).smul hx
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff'.mpr
  intro ε he
  obtain ⟨w,hw,hm⟩ := Metric.dense_iff.mp (elementary_total A r) (v x) (ε/4) (by positivity)
  have h := Metric.mem_ball.mp hw
  filter_upwards [Metric.continuousAt_iff'.mp (hv.continuousAt (x := x)) (ε/4) (by positivity),
    Metric.continuousAt_iff'.mp ((ht w hm).continuousAt (x := x)) (ε/4) (by positivity)]
      with y hy hz
  apply (dist_triangle4 _ (action A r (frames (g y)) w) (action A r (frames (g x)) w) _).trans_lt
  rw [action_dist,action_dist,dist_comm (v y) w]
  linarith [dist_triangle w (v x) (v y),dist_comm (v x) (v y)]

theorem jointly_os {g : Z → Frame} (hg : Continuous g) {v : Z → space A} (hv : Continuous v) :
    Continuous (fun z => representation A r (frames (g z)) (v z)) :=
  (unitary A r).continuous.comp (jointly A r hg ((unitary A r).symm.continuous.comp hv))

end AllSectors.GNS

#print axioms AllSectors.GNS.action_dist
#print axioms AllSectors.GNS.jointly
#print axioms AllSectors.GNS.jointly_os

end AperantonAudit

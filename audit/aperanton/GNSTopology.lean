module

public import GNSContinuity

@[expose] public section

/-!
# The ordinary matrix topology on the native Poincaré group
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

open Scalar.TimeFirst (matrix_proper metric metricInverse matrix_action matrix_inverse_action
  endomorphism front_endomorphism endomorphism_matrix)

lemma continuous_end : Continuous endomorphism := by
  let L : Mat →ₗ[ℝ] Last.Endom := {
    toFun := endomorphism
    map_add' := fun P Q => ContinuousLinearMap.ext fun v => front.injective (by
      rw [_root_.add_apply,map_add,front_endomorphism,front_endomorphism,
        front_endomorphism,Matrix.add_mulVec])
    map_smul' := fun c P => ContinuousLinearMap.ext fun v => front.injective (by
      simp only [_root_.smul_apply,RingHom.id_apply,map_smul,front_endomorphism,
        Matrix.smul_mulVec]) }
  exact L.continuous_of_finiteDimensional

lemma continuous_projection : Continuous (fun g : Frame => (frames g).Λ.mat) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  let v := front.symm (Pi.single j (1 : ℝ))
  have h := (continuous_apply i).comp (front.continuous.comp
    (Frame.continuous_matrix.clm_apply (continuous_const (y := v))))
  refine h.congr fun g => ?_
  change front (g.lin.val.val v) i = matrix g.lin i j
  rw [← matrix_action,show front v = Pi.single j (1 : ℝ) from front.apply_symm_apply _,
    Matrix.mulVec_single_one]
  rfl

lemma inverse_matrix (g : Frame) : endomorphism (metricInverse (matrix g.lin)) =
    (g.lin.val⁻¹).val := by
  apply ContinuousLinearMap.ext
  intro v
  apply front.injective
  rw [front_endomorphism,matrix_inverse_action]

variable {Z : Type*} [TopologicalSpace Z]

theorem topology_iff (g : Z → PoincareProper4D) :
    Continuous (fun z => frames.symm (g z)) ↔
      Continuous (fun z => (g z).a) ∧ Continuous (fun z => (g z).Λ.mat) := by
  let k (z : Z) := frames.symm (g z)
  have hm (z : Z) : matrix (k z).lin = (g z).Λ.mat :=
    congrArg (fun h : PoincareProper4D => h.Λ.mat) (frames.apply_symm_apply (g z))
  have ha (z : Z) : front (k z).offset = (g z).a :=
    congrArg PoincareProper4D.a (frames.apply_symm_apply (g z))
  constructor
  · intro h
    exact ⟨(front.continuous.comp (Frame.continuous_offset.comp h)).congr ha,
      (continuous_projection.comp h).congr hm⟩
  rintro ⟨ht,hl⟩
  have hc : Continuous (fun z => matrix (k z).lin) := hl.congr fun z => (hm z).symm
  have hi : Continuous (fun z => metricInverse (matrix (k z).lin)) :=
    (continuous_const.mul hc.matrix_transpose).mul continuous_const
  have hu : Continuous (fun z => (k z).lin.val) := Units.continuous_iff.mpr
    ⟨(continuous_end.comp hc).congr fun _ => endomorphism_matrix _,
     (continuous_end.comp hi).congr fun _ => inverse_matrix _⟩
  have ho : Continuous (fun z => (k z).offset) := (front.symm.continuous.comp ht).congr
    fun z => by simp only [Function.comp_apply,← ha,front.symm_apply_apply]
  exact continuous_induced_rng.mpr ((hu.subtype_mk (fun z => (k z).lin.property)).prodMk ho)

theorem continuous_action {g : Z → PoincareProper4D} (h : Continuous (fun z => (g z).a))
    (k : Continuous (fun z => (g z).Λ.mat)) {v : Z → H A r} (hv : Continuous v) :
    Continuous (fun z => action A r (g z) (v z)) := by
  simpa only [MulEquiv.apply_symm_apply] using jointly A r ((topology_iff g).mpr ⟨h,k⟩) hv

theorem continuous_representation {g : Z → PoincareProper4D} (h : Continuous (fun z => (g z).a))
    (k : Continuous (fun z => (g z).Λ.mat)) {v : Z → space A} (hv : Continuous v) :
    Continuous (fun z => representation A r (g z) (v z)) := by
  simpa only [MulEquiv.apply_symm_apply] using jointly_os A r ((topology_iff g).mpr ⟨h,k⟩) hv

end AllSectors.GNS

#print axioms AllSectors.GNS.continuous_end
#print axioms AllSectors.GNS.continuous_projection
#print axioms AllSectors.GNS.inverse_matrix
#print axioms AllSectors.GNS.topology_iff
#print axioms AllSectors.GNS.continuous_action
#print axioms AllSectors.GNS.continuous_representation

end AperantonAudit

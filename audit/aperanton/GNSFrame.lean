module

public import GNSBorchers

@[expose] public section

/-!
# Spacetime frames in the two coordinate conventions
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

open Scalar.TimeFirst (matrix_proper metric metricInverse matrix_action matrix_inverse_action chart)

lemma eta : minkowskiEta4 = -metric := by
  ext i j
  simp only [minkowskiEta4,metric,Matrix.neg_apply,Matrix.diagonal_apply]
  split_ifs <;> simp

def linear (g : Frame) : ProperOrthochronousLorentz4 :=
  ⟨matrix g.lin,metricInverse (matrix g.lin),(matrix_proper g.lin).inverse_right,
    (matrix_proper g.lin).inverse_left,by rw [eta,Matrix.mul_neg,Matrix.neg_mul,
      (matrix_proper g.lin).1],(matrix_proper g.lin).2.1,(matrix_proper g.lin).2.2⟩

def translateFrame (g : Frame) : PoincareProper4D := ⟨front g.offset,linear g⟩

theorem acts (g : Frame) (f : JointTest n) :
    schwartzShiftN n (front g.offset)
      (schwartzLorentzN n (linear g)⁻¹ ((transport n).symm f)) =
    (transport n).symm (act n g f) := by
  apply SchwartzMap.ext
  intro x
  change f ((chart n).symm (fun k => Matrix.mulVec (metricInverse (matrix g.lin))
    (x k - front g.offset))) = act n g f ((chart n).symm x)
  rw [JointVacuum.act_apply]
  congr 1
  funext k
  apply front.injective
  change front (front.symm _) = front ((g.lin.val⁻¹).val (front.symm (x k) - g.offset))
  rw [front.apply_symm_apply,← matrix_inverse_action,map_sub,front.apply_symm_apply]

theorem mat_ext {P Q : Mat} (h : ∀ v, Matrix.mulVec P (front v) = Matrix.mulVec Q (front v)) :
    P = Q := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := front.surjective v
  exact h w

theorem onto_frame : Surjective translateFrame := by
  rintro ⟨x,L⟩
  have hp : ProperMatrix L.mat := by
    refine ⟨?_,L.hdet,L.hortho⟩
    have h := L.hmetric
    rw [eta,Matrix.mul_neg,Matrix.neg_mul,neg_inj] at h
    exact h
  refine ⟨⟨hp.toProper,front.symm x⟩,PoincareProper4D.ext (front.apply_symm_apply x)
    (lorentz_ext_mat (mat_ext fun v => ?_))⟩
  exact (matrix_action hp.toProper v).trans (hp.action v)

theorem iso_mul (g h : Frame) :
    translateFrame (g*h) = translateFrame g * translateFrame h := by
  refine PoincareProper4D.ext ?_ (lorentz_ext_mat (mat_ext fun v => ?_))
  · change front (g.lin.val.val h.offset + g.offset) =
      front g.offset + Matrix.mulVec (matrix g.lin) (front h.offset)
    rw [map_add,matrix_action,add_comm]
  change Matrix.mulVec (matrix (g*h).lin) (front v) =
    Matrix.mulVec (matrix g.lin * matrix h.lin) (front v)
  rw [matrix_action,← Matrix.mulVec_mulVec,matrix_action,matrix_action]
  rfl

theorem iso_injective : Injective translateFrame := by
  intro g h he
  have he' : matrix g.lin = matrix h.lin :=
    congrArg (fun k : PoincareProper4D => k.Λ.mat) he
  refine Frame.ext (Units.ext (ContinuousLinearMap.ext fun v => front.injective ?_))
    (front.injective (congrArg PoincareProper4D.a he))
  rw [← matrix_action,← matrix_action,he']

def frames : Frame ≃* PoincareProper4D where
  toEquiv := Equiv.ofBijective _ ⟨iso_injective,onto_frame⟩
  map_mul' := iso_mul

end AllSectors.GNS

#print axioms AllSectors.GNS.eta
#print axioms AllSectors.GNS.acts
#print axioms AllSectors.GNS.mat_ext
#print axioms AllSectors.GNS.onto_frame
#print axioms AllSectors.GNS.iso_mul
#print axioms AllSectors.GNS.iso_injective

end AperantonAudit

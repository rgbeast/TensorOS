module

public import GNSReadback

@[expose] public section

/-!
# The inverse change of fields respects domains and graph closure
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
open Reconstruction (Cyclic)
open OperatorTheory (System)
open ComponentData (concatenate packetStar packetStar_twice packetStar_concatenate
  packetEval mixed_ordered concatenate_assoc vacuum_left vacuum_right)
open JointVacuum (tensor tensorLeft)

variable (Y : System (rank A))

def decodedField (a : Fin n → FullChannelIdx4D) (f : JointTest n) :
    Y.borchers →ₗ[ℂ] Y.borchers :=
  ∑ t : Terms A a, phaseCoeff A t • Y.act ⟨n,source A t,f⟩

def asSystem (a : Fin n → FullChannelIdx4D) (f : JointTest n) : Y.E →ₗ.[ℂ] Y.E :=
  ⟨Y.borchers,Y.borchers.subtype.comp (decodedField A Y a f)⟩

variable {Y} {U : Y.E ≃ₗᵢ[ℂ] H A r}
  (hu : ∀ a, U (Y.packet a) = packetKet A r a)
include hu

theorem inverse_fields (a : Fin n → FullChannelIdx4D) (f : JointTest n) (x : Y.borchers) :
    onDomain A r hu (decodedField A Y a f x) = left A r (block a f) (onDomain A r hu x) := by
  rw [decode_left,decodedField,LinearMap.sum_apply,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,map_sum,map_smul,intertwines]

omit hu in
theorem dual_exists (a : Fin n → FullChannelIdx4D) (f : JointTest n) :
    (asSystem A Y a f).IsClosable := by
  let d : Y.borchers →ₗ[ℂ] Y.borchers :=
    ∑ t : Terms A a, conj (phaseCoeff A t) • Y.act (packetStar ⟨n,source A t,f⟩)
  let D : Y.E →ₗ.[ℂ] Y.E := ⟨Y.borchers,Y.borchers.subtype.comp d⟩
  apply Unbounded.closable (S := D) _ Y.borchers_dense
  change ∀ x y : Y.borchers, ⟪(decodedField A Y a f x : Y.E),(y : Y.E)⟫_ℂ = ⟪(x : Y.E),(d y : Y.E)⟫_ℂ
  intro x y
  simp only [d,decodedField,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul_of_tower,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,Y.act_pair]

theorem native_graphs (a : Fin n → FullChannelIdx4D) (f : JointTest n) (x y : Y.E) :
    (x,y) ∈ (asSystem A Y a f).closure.graph ↔
      (U x,U y) ∈ (operator A r (block a f)).closure.graph := by
  constructor
  · exact Unbounded.map_closed_graph (dual_exists A (Y := Y) a f) (closable A r _)
      U.toLinearIsometry.toContinuousLinearMap (fun u => (LinearPMap.mem_graph_iff _).mpr
        ⟨onDomain A r hu u,rfl,congrArg Subtype.val (inverse_fields A r hu a f u).symm⟩)
  intro h
  have he : ∀ u : Domain A r,
      (U.symm u,U.symm (left A r (block a f) u)) ∈ (asSystem A Y a f).graph := by
    intro u
    obtain ⟨v,rfl⟩ := on_surjective A r hu u
    refine (LinearPMap.mem_graph_iff _).mpr ⟨v,(U.symm_apply_apply _).symm,?_⟩
    rw [← inverse_fields]
    exact (U.symm_apply_apply _).symm
  have h' := Unbounded.map_closed_graph (closable A r (block a f)) (dual_exists A (Y := Y) a f)
    U.symm.toLinearIsometry.toContinuousLinearMap he h
  change (U.symm (U x),U.symm (U y)) ∈ (asSystem A Y a f).closure.graph at h'
  rwa [U.symm_apply_apply,U.symm_apply_apply] at h'

end AllSectors.GNS

#print axioms AllSectors.GNS.inverse_fields
#print axioms AllSectors.GNS.dual_exists
#print axioms AllSectors.GNS.native_graphs

end AperantonAudit

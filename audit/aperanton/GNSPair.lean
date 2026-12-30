module

public import AllReconstruction

@[expose] public section

/-!
# The native physical Gram matrix after removing the Wick factors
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

lemma cross_test (f : JointTest n) (g : JointTest m) :
    (transport (n+m)).symm (cross (Lists.Cut.atLength n m) f g) =
      schwartzStarRevProd n m ((transport n).symm f) ((transport m).symm g) := by
  suffices b : (transport (n+m)).symm (cross (Lists.Cut.atLength n m) f g) =
      conjTensorProduct ((transport n).symm f) ((transport m).symm g) by
    rw [b]
    apply SchwartzMap.ext
    intro x
    rw [Scalar.TimeFirst.conj_tensor_apply]
    rfl
  rw [JointVacuum.cross_order,Scalar.TimeFirst.conjTensorProduct,
    Scalar.TimeFirst.tensorProduct,Scalar.TimeFirst.starTest]
  simp

lemma weight_pair (θ : FullChannelIdx4D → ℝ) (a : Fin n → FullChannelIdx4D)
    (b : Fin m → FullChannelIdx4D) :
    weight θ (joined a b) = weight θ a * weight θ b := by
  let w := fullWickPhase4D (canonicalWickPhaseInr θ)
  change (∏ k, (w ∘ (Lists.Cut.atLength n m).join a b) k) = _
  rw [Lists.Cut.join_map,Lists.Cut.prod_join]
  rfl

include A in
lemma weight_conj (a : Fin n → FullChannelIdx4D) :
    conj (weight θ a) * parity θ a = weight θ a := by
  rw [weight,parity,map_prod,Complex.ofReal_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (star_fullWickPhase4D_mul_theta_eq
    A.hθ_tag A.hθ_dichot (a j)).1

def nativeKet (a : Fin n → FullChannelIdx4D) (f : JointTest n) : H A r :=
  (weight θ a)⁻¹ • mcGNSState (W A r) (AperantonAudit.positive A r) n a ((transport n).symm f)

theorem native_inner (a : Fin n → FullChannelIdx4D) (b : Fin m → FullChannelIdx4D)
    (f : JointTest n) (g : JointTest m) :
    ⟪nativeKet A r a f,nativeKet A r b g⟫_ℂ =
      parity θ a * normalized A r (joined a b) (cross (Lists.Cut.atLength n m) f g) := by
  rw [nativeKet,nativeKet,inner_smul_left,inner_smul_right,mcGNSState_inner_general,
    normalized,_root_.smul_apply,smul_eq_mul,weight_pair]
  change _ = parity θ a * (_ * W A r (n+m) (joined a b)
    ((transport (n+m)).symm (cross (Lists.Cut.atLength n m) f g)))
  rw [cross_test,joined,join_order,map_inv₀]
  have hc : (conj (weight θ a))⁻¹ = parity θ a * (weight θ a)⁻¹ := by
    apply mul_left_cancel₀ (show conj (weight θ a) ≠ 0 from
      (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr (weight_ne _ _))
    rw [← mul_assoc,weight_conj A,mul_inv_cancel₀ (weight_ne _ _),
      mul_inv_cancel₀ (by simpa using weight_ne θ a)]
  rw [hc,mul_inv_rev]
  change _ * (_ * W A r _ (Fin.append (a ∘ Fin.rev) b) _) = _
  ring

theorem native_vacuum (a : Fin 0 → FullChannelIdx4D) (f : JointTest 0) :
    nativeKet A r a f = f 0 • AperantonAudit.vacuum A r := by
  rw [nativeKet,mcGNSState_zero,Scalar.TimeFirst.transport_symm_apply,
    map_zero,weight,Finset.prod_of_isEmpty,inv_one,one_smul]

end AllSectors.GNS

#print axioms AllSectors.GNS.cross_test
#print axioms AllSectors.GNS.weight_pair
#print axioms AllSectors.GNS.weight_conj
#print axioms AllSectors.GNS.native_inner
#print axioms AllSectors.GNS.native_vacuum

end AperantonAudit

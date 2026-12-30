module

public import GNSExpansion

@[expose] public section

/-!
# The physical comparison preserves all joint scalar products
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

include e

theorem pair_value (b : FullBoundary X B) (k : Kinematics B) (h : Basic X)
    (i : Fin n → Index (rank A)) (j : Fin m → Index (rank A)) (f : JointTest (n+m)) :
    factors (joined i j) * B (joined i j) f =
      ∑ u : (family A).Terms i, ∑ v : (family A).Terms j,
        (family A).coeff i u * (family A).coeff j v *
        normalized A r (A.basisChan ∘
          joined ((family A).word i u) ((family A).word j v)) f := by
  have t := congrArg (fun q : JointVacuum.Functional (n+m) => q f)
    (AllSectors.reverse A r e b k h (joined i j))
  simp only [Family.combine,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] at t
  exact t.trans (expand_pair (family A).slot i j (family A).basis (family A).entry
    (fun a => normalized A r (A.basisChan ∘ a) f))

theorem packed_inner (b : FullBoundary X B) (k : Kinematics B) (h : Basic X)
    (i : Fin n → Index (rank A)) (j : Fin m → Index (rank A))
    (f : JointTest n) (g : JointTest m) :
    ⟪packed A r i f,packed A r j g⟫_ℂ =
      conj (factors i) * factors j * B (joined i j) (cross (Lists.Cut.atLength n m) f g) := by
  rw [← TensorOS.parity_factors, mul_assoc (TensorOS.parity i),← factors_joined,
    mul_assoc,pair_value A r e b k h]
  simp only [packed,Family.combine,inner_sum,sum_inner,inner_smul_left,inner_smul_right,
    Family.coeff_real,native_inner,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  let p := (family A).word i u
  let q := (family A).word j v
  have hs : parity θ (A.basisChan ∘ p) * (family A).coeff i u =
      TensorOS.parity i * (family A).coeff i u := (family A).coeff_sign i u
  have ht : A.basisChan ∘ joined p q =
      joined (A.basisChan ∘ p) (A.basisChan ∘ q) :=
    Lists.Cut.join_map _ _ _ _
  rw [ht]
  have hc := congrArg (fun c => c * ((family A).coeff j v *
    normalized A r (joined (A.basisChan ∘ p) (A.basisChan ∘ q))
      (cross (Lists.Cut.atLength n m) f g))) hs
  unfold p q at hc
  convert hc using 1 <;> ring

omit e in
def componentKet (i : Fin n → Index (rank A)) (f : JointTest n) : H A r :=
  (factors i)⁻¹ • packed A r i f

omit e in
def packetKet (p : TestPacket (rank A)) := componentKet A r p.labels p.test

theorem component_inner (b : FullBoundary X B) (k : Kinematics B) (h : Basic X)
    (i : Fin n → Index (rank A)) (j : Fin m → Index (rank A))
    (f : JointTest n) (g : JointTest m) :
    ⟪componentKet A r i f,componentKet A r j g⟫_ℂ =
      B (joined i j) (cross (Lists.Cut.atLength n m) f g) := by
  rw [componentKet,componentKet,inner_smul_left,inner_smul_right,packed_inner A r e b k h,
    map_inv₀,← mul_assoc,← mul_assoc,← mul_inv,inv_mul_cancel₀ (mul_ne_zero
      (by simpa using factors_ne i) (factors_ne j)),one_mul]

theorem gram (b : FullBoundary X B) (k : Kinematics B) (h : Basic X)
    (p q : TestPacket (rank A)) :
    ⟪packetKet A r p,packetKet A r q⟫_ℂ = mixed B p q :=
  component_inner A r e b k h p.labels q.labels p.test q.test

omit e in
theorem decode (a : Fin n → FullChannelIdx4D) (f : Test n) :
    mcGNSState (W A r) (AperantonAudit.positive A r) n a f =
      ∑ t : Terms A a, phaseCoeff A t • componentKet A r (source A t) (transport n f) := by
  have hi := congrArg (fun v => weight θ a • v) (native_expansion A r a (transport n f))
  rw [nativeKet,smul_inv_smul₀ (weight_ne _ _),ContinuousLinearEquiv.symm_apply_apply,
    Finset.smul_sum] at hi
  refine hi.trans (Finset.sum_congr rfl fun t _ => ?_)
  rw [componentKet,phaseCoeff,smul_smul,smul_smul,mul_assoc,
    mul_inv_cancel₀ (factors_ne _),mul_one]

end AllSectors.GNS

#print axioms AllSectors.GNS.pair_value
#print axioms AllSectors.GNS.packed_inner
#print axioms AllSectors.GNS.component_inner
#print axioms AllSectors.GNS.gram
#print axioms AllSectors.GNS.decode

end AperantonAudit

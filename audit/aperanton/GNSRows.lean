module

public import GNSOrbit

@[expose] public section

/-!
# Continuation of the Haar moment intertwiner in all polarizations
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

def letters (i : Fin n → Index (rank A)) (u : (family A).Terms i) :=
  A.basisChan ∘ (family A).word i u

def nativeEntry (i : Fin n → Index (rank A)) (l u : (family A).Terms i) (g : ComplexSO4) :=
  ∏ k, A.M_cso4 (i k).1.sector g (l k) (u k)

def converted (i : Fin n → Index (rank A)) (l u : (family A).Terms i) (g : ComplexSO4) :=
  (weight θ (letters A i u))⁻¹ * (nativeEntry A i l u g * weight θ (letters A i l))

lemma on_rotations (i : Fin n → Index (rank A)) (l u : (family A).Terms i) (R : Rot) :
    converted A i l u (embedSO4Real R) =
      ∏ k, (A.D_so4 (i k).1.sector R (l k) (u k) : ℂ) := by
  apply mul_left_cancel₀ (weight_ne θ (letters A i u))
  rw [converted,mul_inv_cancel_left₀ (weight_ne _ _)]
  unfold nativeEntry weight
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ =>
    A.hM_embedSO4 (i k).1.sector R (l k) (u k)

def residual (i : Fin n → Index (rank A)) (l : (family A).Terms i) (g : ComplexSO4) :=
  (∑ b : Indices i, tensorEntry g.mat i b * (family A).coeff (reindex i b) l) -
    ∑ u : (family A).Terms i, (family A).coeff i u * converted A i l u g

lemma vanishes (i : Fin n → Index (rank A)) (l : (family A).Terms i) (R : Rot) :
    residual A i l (embedSO4Real R) = 0 := by
  apply sub_eq_zero.mpr
  change (∑ b : Indices i, tensorEntry (liftMat R.val) i b *
    (family A).coeff (reindex i b) l) = _
  rw [Family.row_rotation]
  simp only [Family.row,Fintype.prod_sum,Finset.prod_mul_distrib,on_rotations]
  rfl

theorem along (i : Fin n → Index (rank A)) (l : (family A).Terms i) (P Q : SmallRot) :
    Differentiable ℂ (fun z => residual A i l (path P Q z)) := by
  apply Differentiable.sub
  · apply Differentiable.fun_sum
    intro b _
    exact (Differentiable.fun_finsetProd fun k _ =>
      Differentiable.fun_finsetProd fun j _ =>
        path_tensor P Q (b k j) ((i k).2 j)).mul_const _
  apply Differentiable.fun_sum
  intro u _
  exact (((Differentiable.fun_finsetProd fun k _ =>
    path_native A P Q (i k).1.sector (l k) (u k)).mul_const _).const_mul _).const_mul _

theorem lorentz_rows (i : Fin n → Index (rank A)) (l : (family A).Terms i)
    (L : ProperOrthochronousLorentz4) :
    (∑ b : Indices i, tensorEntry (embedLorentzWick L).mat i b *
      (family A).coeff (reindex i b) l) =
    ∑ u : (family A).Terms i, (family A).coeff i u *
      converted A i l u (embedLorentzWick L) := by
  obtain ⟨P,Q,z,he⟩ := path_hit L
  rw [← he]
  exact sub_eq_zero.mp (real_identity (along A i l P Q) (c := 0)
    (fun t => by rw [path_real,vanishes]) z)

end AllSectors.GNS

#print axioms AllSectors.GNS.on_rotations
#print axioms AllSectors.GNS.vanishes
#print axioms AllSectors.GNS.along
#print axioms AllSectors.GNS.lorentz_rows

end AperantonAudit

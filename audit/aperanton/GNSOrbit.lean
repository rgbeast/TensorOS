module

public import GNSAction

@[expose] public section

/-!
# A single analytic curve comparing the two finite-dimensional actions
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

def path (P Q : SmallRot) (z : ℂ) : ComplexSO4 :=
  embedSO4Real (so4BlockSO3 P) * complexSO4Rot01 z * embedSO4Real (so4BlockSO3 Q)

lemma path_real (P Q : SmallRot) (t : ℝ) :
    path P Q t = embedSO4Real (so4BlockSO3 P * so4Rot01 t * so4BlockSO3 Q) := by
  rw [path,map_mul,map_mul,(embedLorentzWick_boost01_eq t 0 P).1]

lemma path_hit (L : ProperOrthochronousLorentz4) :
    ∃ (P Q : SmallRot) (z : ℂ), path P Q z = embedLorentzWick L := by
  obtain ⟨P,Q,t,_,_,h⟩ := properOrthochronousLorentz4_eq_so3_boost01_so3 L
  refine ⟨P,Q,I*t,?_⟩
  rw [h,map_mul,map_mul,path,(embedLorentzWick_boost01_eq 0 t P).2.1,
    (embedLorentzWick_boost01_eq 0 0 P).2.2,(embedLorentzWick_boost01_eq 0 0 Q).2.2]

lemma path_tensor (P Q : SmallRot) : Entire (fun z => (path P Q z).mat) := by
  have hh : Entire complexSO4Rot01Mat := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [complexSO4Rot01Mat]
  exact ((Entire.const (embedSO4Real (so4BlockSO3 P)).mat).mul hh).mul
    (Entire.const (embedSO4Real (so4BlockSO3 Q)).mat)

lemma path_native (P Q : SmallRot) (s : A.SectorIdx) (j i : Fin (A.secDim s)) :
    Differentiable ℂ (fun z => A.M_cso4 s (path P Q z) j i) := by
  have h (l k : Fin (A.secDim s)) :
      Differentiable ℂ (fun z => A.M_cso4 s (complexSO4Rot01 z) l k) := by
    have hd : Differentiable ℂ (fun z : ℂ => -I*z) := by fun_prop
    simpa only [Function.comp_def,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul] using
      (A.hM_holo_rot01 s k l).comp hd
  simp only [path,map_mul,Matrix.mul_apply]
  exact Differentiable.fun_sum fun _ _ => (Differentiable.fun_sum fun _ _ =>
    (h _ _).const_mul _).mul_const _

end AllSectors.GNS

#print axioms AllSectors.GNS.path_real
#print axioms AllSectors.GNS.path_hit
#print axioms AllSectors.GNS.path_tensor
#print axioms AllSectors.GNS.path_native

end AperantonAudit

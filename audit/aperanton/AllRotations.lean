module

public import SectorActions

@[expose] public section

/-!
# Reflection parity of the external representations for every proper rotation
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

open Aperanton.LorentzForwardTube4D Matrix
open Aperanton.ContinuumO4Restoration4D
open TensorWightman.QFT.Scalar.TimeFirst (Mat)
open TensorOS.Cartesian
namespace AllSectors

abbrev SmallRot := Matrix.specialOrthogonalGroup (Fin 3) ℝ

lemma fixed (R : Rot) (h : ∀ i, R.val i 0 = if i = 0 then 1 else 0) :
    ∃ U : SmallRot, R = so4BlockSO3 U := by
  have ho := (mem_orthogonalGroup_iff' _ _).mp R.property.1
  have ht (j : Fin 3) : R.val 0 j.succ = 0 := by
    have hh := congrArg (fun A : Mat => A 0 j.succ) ho
    simpa [Matrix.mul_apply,h,ite_mul,Matrix.one_apply,(Fin.succ_ne_zero j).symm] using hh
  let B := R.val.submatrix Fin.succ Fin.succ
  have he : blockSO3Mat B = R.val := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [B,ht,h]
  have hb : Bᵀ * B = 1 := by
    have t : blockSO3Mat (Bᵀ * B) = blockSO3Mat 1 := by
      rw [blockSO3Mat_mul,← blockSO3Mat_transpose,he,ho,blockSO3Mat_one]
    exact Matrix.ext fun i j => congrArg (fun M : Mat => M i.succ j.succ) t
  have hd : B.det = 1 := by rw [← blockSO3Mat_det,he,proper_det]
  exact ⟨⟨B,(mem_orthogonalGroup_iff' _ _).mpr hb,hd⟩,Subtype.ext he.symm⟩

lemma align (R : Rot) : ∃ (U : SmallRot) (α : ℝ),
    ∀ i : Fin 4, (so4BlockSO3 U * R).val i 0 = (mcRot01SO4 α).val i 0 := by
  let v (i : Fin 4) := R.val i 0
  obtain ⟨U,hu⟩ := so3AlignAxis0 (fun i => v i.succ)
  have hn := congrArg (fun M : Mat => M 0 0)
    ((mem_orthogonalGroup_iff' _ _).mp R.property.1)
  have hs : (v 1)^2 + (v 2)^2 + (v 3)^2 = 1 - (v 0)^2 := by
    simp [Matrix.mul_apply,Fin.sum_univ_four] at hn
    unfold v
    nlinarith
  have hd : -1 ≤ v 0 ∧ v 0 ≤ 1 := abs_le.mp (entry_bound (inc R) 0 0)
  refine ⟨U,Real.arccos (v 0),?_⟩
  intro i
  change (blockSO3Mat U.val *ᵥ v) i =
    rot01Matrix (Real.cos (Real.arccos (v 0))) (Real.sin (Real.arccos (v 0))) i 0
  rw [Real.cos_arccos hd.1 hd.2,Real.sin_arccos,← hs]
  cases i using Fin.cases with
  | zero => exact blockSO3Mat_mulVec_zero _ _
  | succ j =>
    rw [blockSO3Mat_mulVec_succ,hu]
    fin_cases j <;> rfl

theorem decomposition (R : Rot) :
    ∃ (U V : SmallRot) (α : ℝ), R = so4BlockSO3 U * mcRot01SO4 α * so4BlockSO3 V := by
  obtain ⟨U,α,h⟩ := align R
  let Q := mcRot01SO4 α
  let P := so4BlockSO3 U * R
  have he (i) : (Q⁻¹ * P).val i 0 = if i = 0 then 1 else 0 := by
    have hm : (Q⁻¹ * Q).val i 0 = if i = 0 then 1 else 0 := by
      rw [inv_mul_cancel]
      exact Matrix.one_apply ..
    refine Eq.trans ?_ hm
    change ((Q⁻¹).val * P.val) i 0 = ((Q⁻¹).val * Q.val) i 0
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (h j)
  obtain ⟨V,hv⟩ := fixed _ he
  have hi : so4BlockSO3 U⁻¹ = (so4BlockSO3 U)⁻¹ := by
    apply Subtype.ext
    change blockSO3Mat U.valᵀ = (blockSO3Mat U.val)ᵀ
    rw [blockSO3Mat_transpose]
  refine ⟨U⁻¹,V,α,?_⟩
  rw [hi,← hv,mul_assoc,← inv_mul_eq_iff_eq_mul,inv_inv]
  exact (mul_inv_cancel_left Q P).symm

lemma block (R : SmallRot) : Cartesian.mirror (so4BlockSO3 R) = so4BlockSO3 R := by
  apply Subtype.ext
  change CompactOS.reversal * blockSO3Mat R.val * CompactOS.reversal = _
  change _ = blockSO3Mat R.val
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [CompactOS.reversal,mul_diagonal,diagonal_mul]

lemma plane (t : ℝ) : Cartesian.mirror (mcRot01SO4 t) = mcRot01SO4 (-t) := by
  apply Subtype.ext
  change CompactOS.reversal * rot01Matrix (Real.cos t) (Real.sin t) *
    CompactOS.reversal = rot01Matrix (Real.cos (-t)) (Real.sin (-t))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CompactOS.reversal,mul_diagonal,diagonal_mul,rot01Matrix]

lemma prod (R U : Rot) :
    Cartesian.mirror (R * U) = Cartesian.mirror R * Cartesian.mirror U := by
  apply inc_inj
  rw [inc_mirror,inc_mul,inc_mul,inc_mirror,inc_mirror]
  simp only [mul_assoc,← mul_assoc J J _,J_sq,one_mul]

def Equivariant (s : A.SectorIdx) (R : Rot) : Prop :=
  ∀ i j, θ (A.basisChan ⟨s,j⟩) * A.D_so4 s (Cartesian.mirror R) i j =
    θ (A.basisChan ⟨s,i⟩) * A.D_so4 s R i j

lemma closed (s : A.SectorIdx) (R U : Rot) (h : Equivariant A s R)
    (g : Equivariant A s U) : Equivariant A s (R*U) := by
  intro i j
  rw [prod,A.hD_mul,A.hD_mul,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm,g,← mul_assoc,mul_comm _ (θ _),h,mul_assoc]

theorem parity_action (s : A.SectorIdx) (R : Rot) : Equivariant A s R := by
  obtain ⟨U,V,t,rfl⟩ := decomposition R
  have h (B : SmallRot) : Equivariant A s (so4BlockSO3 B) := by
    intro i j
    rw [block]
    exact A.hD_so3_theta s B i j
  refine closed _ _ _ _ (closed _ _ _ _ (h U) ?_) (h V)
  intro i j
  rw [plane]
  exact A.hD_rot01_theta s t i j

def action (s : A.SectorIdx) : Cartesian.Action (A.secDim s) :=
  ⟨A.D_so4 s,fun j => θ (A.basisChan ⟨s,j⟩),fun _ => A.hmc_os.1 _,A.hD_one s,
    A.hD_mul s,A.hD_cont s,parity_action A s⟩

end AllSectors

#print axioms AllSectors.fixed
#print axioms AllSectors.align
#print axioms AllSectors.decomposition

#print axioms AllSectors.parity_action

end AperantonAudit

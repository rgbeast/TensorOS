module

public import AllBoundary

@[expose] public section

/-!
# The canonical time-covariant representative on the original test space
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

def turn (n : ℕ) : OffDiagSchwartzSubmodule n →ₗ[ℂ] OffDiagSchwartzSubmodule n where
  toFun := offDiagO4N n thetaMat4D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma turn_apply (f : OffDiagSchwartzSubmodule n) (x : Events n) :
    (turn n f).val x = f.val (TensorOS.theta x) := Lift.time_apply f x

lemma twice (f : OffDiagSchwartzSubmodule n) : turn n (turn n f) = f := by
  apply Subtype.ext
  exact SchwartzMap.ext fun x => by rw [turn_apply,turn_apply,theta_twice]

def parity (θ : FullChannelIdx4D → ℝ) (a : Fin n → FullChannelIdx4D) : ℂ :=
  ((∏ k, θ (a k) : ℝ) : ℂ)

include A in
lemma parity_sq (a : Fin n → FullChannelIdx4D) : parity θ a * parity θ a = 1 := by
  simp only [parity,← Complex.ofReal_mul,← Finset.prod_mul_distrib,A.hmc_os.1,
    Finset.prod_const_one,Complex.ofReal_one]

include A in
lemma parity_norm (a : Fin n → FullChannelIdx4D) : ‖parity θ a‖ = 1 := by
  have h := congrArg norm (parity_sq A a)
  rw [norm_mul,norm_one] at h
  nlinarith [norm_nonneg (parity θ a)]

def project (M : Lift.Family) (θ : FullChannelIdx4D → ℝ) : Lift.Family :=
  fun n a => (2:ℂ)⁻¹ • (M n a + parity θ a • (M n a).comp (turn n))

lemma project_apply (a : Fin n → FullChannelIdx4D) (f : OffDiagSchwartzSubmodule n) :
    project M θ n a f = (M n a f + parity θ a * M n a (turn n f))/2 := by
  change (2:ℂ)⁻¹ * (M n a f + parity θ a * M n a (turn n f)) = _
  ring

include A

theorem covariance : Lift.Covariance (project M θ) θ := by
  intro n a f
  change project M θ n a (turn n f) = parity θ a * project M θ n a f
  rw [project_apply,twice,project_apply,mul_div_assoc',mul_add,← mul_assoc,parity_sq A,one_mul,add_comm]

theorem fixed_iff : project M θ = M ↔ Lift.Covariance M θ := by
  constructor
  · intro h; rw [← h]; exact covariance A
  intro h
  funext n a
  apply LinearMap.ext
  intro f
  have he : M n a (turn n f) = parity θ a * M n a f := h n a f
  rw [project_apply,he,← mul_assoc,parity_sq A]
  ring

theorem unit (a : Fin 0 → FullChannelIdx4D) (f : OffDiagSchwartzSubmodule 0) :
    project M θ 0 a f = f.val 0 := by
  rw [project_apply,A.hmc_os.2.1,A.hmc_os.2.1,turn_apply,
    show TensorOS.theta (0 : Events 0) = 0 from Subsingleton.elim _ _]
  simp only [parity,Finset.prod_of_isEmpty,Complex.ofReal_one]
  ring

theorem real_data (a : Fin n → FullChannelIdx4D) (f : OffDiagSchwartzSubmodule n)
    (hf : ∀ x, (f.val x).im = 0) : (project M θ n a f).im = 0 := by
  have hr := A.hReal_mix n a f hf
  have hh := A.hReal_mix n a (turn n f) fun x => by rw [turn_apply,hf]
  have hz : (parity θ a).im = 0 := Complex.ofReal_im _
  simp [project_apply,hz,hr,hh]

theorem permute (a : Fin n → FullChannelIdx4D) (σ : Equiv.Perm (Fin n))
    (f : OffDiagSchwartzSubmodule n) :
    project M θ n (a ∘ σ.symm) (offDiagPermN n σ f) = project M θ n a f := by
  have he : turn n (offDiagPermN n σ f) = offDiagPermN n σ (turn n f) := rfl
  have hp : parity θ (a ∘ σ.symm) = parity θ a :=
    congrArg Complex.ofReal (Equiv.prod_comp σ.symm (θ ∘ a))
  rw [project_apply,he,A.hPerm_mix,A.hPerm_mix,hp,project_apply]

theorem translation (a : Fin n → FullChannelIdx4D) (v : Spacetime4)
    (f : OffDiagSchwartzSubmodule n) :
    project M θ n a (offDiagShiftN n v f) = project M θ n a f := by
  have he : turn n (offDiagShiftN n v f) = offDiagShiftN n (TensorOS.reflect v) (turn n f) := by
    apply Subtype.ext
    apply SchwartzMap.ext
    intro x
    rw [turn_apply]
    change f.val (TensorOS.theta x - (fun _ => v)) = (turn n f).val (x - (fun _ => TensorOS.reflect v))
    rw [turn_apply]
    apply congrArg f.val
    funext k j
    by_cases h : j = 0 <;> simp [TensorOS.theta,TensorOS.reflect,h]
    ring
  rw [project_apply,he,A.hmc_os.2.2.1,A.hmc_os.2.2.1,project_apply]

omit A in
lemma norm_integral (f : OffDiagSchwartzSubmodule n) :
    (∫ x, ‖(turn n f).val x‖) = ∫ x, ‖f.val x‖ := by
  simp only [turn_apply]
  exact (theta_volume n).integral_comp
    (JointVacuum.onEach TensorOS.reflect n).toHomeomorph.measurableEmbedding fun x => ‖f.val x‖

omit A in
lemma on_shell (f : OffDiagSchwartzSubmodule n) (δ : ℝ)
    (h : ∀ x, f.val x ≠ 0 → x ∈ offDiagShell4D n δ) :
    ∀ x, (turn n f).val x ≠ 0 → x ∈ offDiagShell4D n δ := by
  intro x hx
  apply mirror_separation (f := (convertTest n).symm f) (δ := δ) h x
  rw [mirror_apply]
  exact (map_ne_zero (starRingEnd ℂ)).mpr ((turn_apply f x) ▸ hx)

theorem bound : Lift.Estimate (project M θ) A.C_chan A.p_chan := by
  intro n a δ hd f hs
  have h₁ := A.hShell_growth n a hd f hs
  have h₂ := A.hShell_growth n a hd (turn n f) (on_shell f δ hs)
  rw [norm_integral] at h₂
  rw [project_apply,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (norm_add_le _ _).trans
  rw [norm_mul,parity_norm A,one_mul]
  unfold Lift.weight
  linarith

end AllSectors

#print axioms AllSectors.twice
#print axioms AllSectors.parity_sq
#print axioms AllSectors.covariance
#print axioms AllSectors.fixed_iff
#print axioms AllSectors.unit
#print axioms AllSectors.real_data
#print axioms AllSectors.permute
#print axioms AllSectors.translation

#print axioms AllSectors.norm_integral
#print axioms AllSectors.bound

end AperantonAudit

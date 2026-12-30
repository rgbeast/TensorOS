module

public import AllLinks
public import LiftSharp

@[expose] public section

/-!
# The coefficient cost of representing a physical component by native words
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

open TensorOS.Separated
open TensorWightman.QFT.JointVacuum (Functional)
open TensorWightman.QFT.Scalar.TimeFirst (pull)

namespace AllSectors

variable {J : Type} [Fintype J] {Y : Distributions ρ} {D : Kernels ρ}
  (i : Fin n → Index ρ) (a : J → Fin n → FullChannelIdx4D) (c : J → ℂ)

/-- No factorization of the coefficients across sites is required. -/
def coefficientCost := ∑ j, ‖c j‖ * ∏ k, A.C_chan (a j k)

def window (δ : ℝ) :=
  ∑ j, ‖c j‖ * ((∏ k, A.C_chan (a j k)) * (n.factorial:ℝ)^2 *
    (1 + (δ⁻¹)^(∑ k, A.p_chan (a j k))))

theorem window_one :
    window A a c 1 = coefficientCost A a c * (n.factorial:ℝ)^2 * 2 := by
  simp only [coefficientCost, window, inv_one, one_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem change_coefficients (h : Basic Y) (b : FullBoundary Y D) :
    D i = ∑ j, c j • pull (W A r n (a j)) ↔
      CompactOS.restrict Y i =
        ∑ j, (factors i * c j * weight θ (a j)) • coreForms M n (a j) := by
  obtain ⟨_,⟨t,v,_,_,⟨p,k,_⟩,_⟩,_⟩ := CompactOS.reconstruct (strong A r)
  rw [(Link.of_boundary b h i).eq_iff (Link.mix
    (fun j => link A r t p k v (a j)) (fun j => factors i * c j * weight θ (a j)))]
  have he : (∑ j, (factors i * c j * weight θ (a j)) • normalized A r (a j)) =
      factors i • (∑ j, c j • pull (W A r n (a j))) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [normalized,smul_smul,mul_assoc,mul_inv_cancel₀ (weight_ne θ _),mul_one]
  rw [he]
  constructor
  · exact congrArg (fun v : Functional n => factors i • v)
  intro heq
  have hh := congrArg (fun v : Functional n => (factors i)⁻¹ • v) heq
  simpa only [inv_smul_smul₀ (factors_ne i)] using hh

omit A in
lemma scalar_unit (θ : FullChannelIdx4D → ℝ) (x : Fin n → FullChannelIdx4D) :
    ‖weight θ x‖ = 1 := by
  rw [weight,norm_prod]
  exact Finset.prod_eq_one fun _ _ =>
    (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ) _).1

theorem shell_cost {δ : ℝ} (hd : 0 < δ) (f : CoreTest n)
    (hs : ∀ y, f.val y ≠ 0 → Shell.EuclideanSep y δ)
    (e : CompactOS.restrict Y i =
      ∑ j, (factors i * c j * weight θ (a j)) • coreForms M n (a j)) :
    ‖CompactOS.restrict Y i f‖ ≤ window A a c δ * ∫ x, ‖f.val x‖ := by
  rw [e,window,Finset.sum_mul]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul,norm_mul,norm_mul,factors_norm,scalar_unit,one_mul,mul_one,mul_assoc]
  have hu := A.hShell_growth n (a j) hd (convertTest n f) (fun y hy => hs y hy)
  rw [← Nat.cast_sum,_root_.zpow_neg,zpow_natCast,← inv_pow] at hu
  exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)

theorem point_cost {G : Schwinger ρ} (d : FullDensity Y G) (h : Basic Y)
    (b : FullBoundary Y D) (e : D i = ∑ j, c j • pull (W A r n (a j)))
    {x : Events n} (hx : Shell.EuclideanSep x 1) :
    ‖G i x‖ ≤ coefficientCost A a c * (n.factorial:ℝ)^2 * 2 := by
  rw [← window_one,← pow_one ‖G i x‖]
  apply Shell.point_bound d (i := i) _ _ one_pos hx
  · intro t ht
    have := ht.ne'
    unfold window
    fun_prop
  intro δ hd f hf hs
  have ht : tsupport ⇑f.val ⊆ offDiagShell4D n δ :=
    closure_minimal hs (isClosed_offDiagShell4D n δ)
  have HC : tsupport ⇑f.val ⊆ clear n :=
    fun _ hy => Shell.EuclideanSep.injective (ht hy) hd
  simp only [pow_one]
  exact shell_cost A i a c hd ⟨f.val,hf,HC⟩ hs
    ((change_coefficients A r i a c h b).mp e)

end AllSectors

#print axioms AllSectors.window_one
#print axioms AllSectors.change_coefficients
#print axioms AllSectors.shell_cost
#print axioms AllSectors.point_cost

end AperantonAudit

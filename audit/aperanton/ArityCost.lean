module

public import ChannelCost

@[expose] public section

/-!
# Sharp admission for physical components with exponential coefficient cost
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
open TensorWightman.QFT.Scalar.TimeFirst (pull)

namespace AllSectors

variable {J : Type} [Fintype J] {p : ℕ} {D : Kernels Scalar.rank}

theorem grid_cost (b : FullBoundary (Gaussian.hierarchy p) D)
    (R : ℕ) (hr : 0 < R) (i : Fin ((8*R)^4) → Index Scalar.rank)
    (a : J → Fin ((8*R)^4) → FullChannelIdx4D) (c : J → ℂ)
    (e : D i = ∑ j, c j • pull (W A r _ (a j))) :
    ((R:ℝ)^((8*R)^4))^p ≤ coefficientCost A a c * (((8*R)^4).factorial:ℝ)^2 * 2 := by
  obtain ⟨x,hx,hg⟩ := Gaussian.dense_grid R hr
  have h := point_cost A r i a c (Gaussian.full p) (Gaussian.euclidean p).basic b e
    (Shell.of_spacing hx)
  simp only [Gaussian.density,Gaussian.value,Complex.norm_real,Real.norm_eq_abs,abs_pow] at h
  exact (pow_le_pow_left₀ (by positivity) (hg.trans (le_abs_self _)) p).trans h

/-- Both the system and the coefficients may be chosen anew at each order. -/
theorem cost_lower_bound (b : FullBoundary (Gaussian.hierarchy p) D) (hp : 8 < p)
    (C : ℝ) (hc : 1 ≤ C) (R : ℕ) (hR : 2*C*8^8 < (R:ℝ))
    (i : Fin ((8*R)^4) → Index Scalar.rank)
    (a : J → Fin ((8*R)^4) → FullChannelIdx4D) (c : J → ℂ)
    (e : D i = ∑ j, c j • pull (W A r _ (a j))) :
    C^((8*R)^4) < coefficientCost A a c := by
  have hc' := zero_lt_one.trans_le hc
  have hr : 0 < R := by exact_mod_cast (show (0:ℝ) < R from lt_trans (by positivity) hR)
  let n := (8*R)^4
  have hn : 0 < n := by unfold n; positivity
  have hpow : 2*C * (n:ℝ)^2 < (R:ℝ)^p := by
    calc
      _ = 2*C * 8^8 * (R:ℝ)^8 := by unfold n; push_cast; rw [← pow_mul,mul_pow]; ring
      _ < R * (R:ℝ)^8 := by gcongr
      _ = (R:ℝ)^(8+1) := (pow_succ' ..).symm
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hr) hp
  have hF : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have ht : (2:ℝ) ≤ 2^n := le_self_pow₀ (by norm_num) hn.ne'
  by_contra! h
  apply (grid_cost A r b R hr i a c e).not_gt
  calc
    _ ≤ C^n * (n.factorial:ℝ)^2 * 2 := by gcongr
    _ ≤ C^n * ((n:ℝ)^n)^2 * 2^n := by gcongr
    _ = (2*C * (n:ℝ)^2)^n := by rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm]; ring
    _ < ((R:ℝ)^p)^n := pow_lt_pow_left₀ hpow (by positivity) hn.ne'
    _ = ((R:ℝ)^n)^p := by rw [← pow_mul,← pow_mul,Nat.mul_comm]


/-- The upper bound is uniform. Even the native system need not be uniform. -/
def ExponentialCost (D : Kernels Scalar.rank) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (i : Fin n → Index Scalar.rank),
    ∃ (s : Lift.ScalarPart) (N : Lift.Family) (t : FullChannelIdx4D → ℝ)
      (U : MCTensorSO4System s N t) (g : Lift.Covariance N t)
      (J : Type) (_ : Fintype J) (a : J → Fin n → FullChannelIdx4D) (c : J → ℂ),
        coefficientCost U a c ≤ C^n ∧ D i = ∑ j, c j • pull (W U g n (a j))

theorem exponential_cost_iff (b : FullBoundary (Gaussian.hierarchy p) D) :
    ExponentialCost D ↔ p ≤ 8 := by
  constructor
  · rintro ⟨C,hC,u⟩
    by_contra! hp
    obtain ⟨R,hR⟩ := exists_nat_gt (2*C*8^8)
    obtain ⟨s,N,t,U,g,J,inst,a,c,h,e⟩ := u ((8*R)^4) (fun _ => Scalar.label)
    exact h.not_gt (cost_lower_bound U g b hp C hC R hR _ a c e)
  intro hp
  obtain ⟨s,N,t,⟨U⟩,g,ha⟩ := (Lift.scalar_iff p).mpr hp
  let u := embedTag4D .scalar0pp
  refine ⟨U.C_chan u,U.hC_chan_ge_one _,?_⟩
  intro n i
  let x : Fin n → FullChannelIdx4D := fun _ => u
  let z := (factors i * weight t x)⁻¹
  refine ⟨s,N,t,U,g,Unit,inferInstance,(fun _ => x),(fun _ => z),?_,?_⟩
  · have hz : ‖z‖ = 1 := by unfold z; rw [norm_inv,norm_mul,
      factors_norm,scalar_unit,mul_one,inv_one]
    simp [coefficientCost,hz,x]
  rw [change_coefficients U g i (fun _ : Unit => x) (fun _ => z) (Gaussian.euclidean p).basic b]
  have hz : factors i * z * weight t x = 1 := by
    rw [mul_right_comm]
    exact mul_inv_cancel₀ (mul_ne_zero (factors_ne i) (weight_ne t _))
  simp only [Fintype.sum_unique,hz,one_smul]
  exact LinearMap.ext fun f => ha i (convertTest n f)


/-- Any fixed finite substitution at a scalar site has exponential cost. -/
theorem mixing_cost (u : Shell.Mixing (Index Scalar.rank) FullChannelIdx4D)
    (i : Fin n → Index Scalar.rank) :
    coefficientCost A
        (fun a : (k : Fin n) → u.terms (i k) => fun k => u.atom (i k) (a k))
        (fun a => ∏ k, u.weight (i k) (a k)) =
      (∑ j, ‖u.weight Scalar.label j‖ * A.C_chan (u.atom Scalar.label j))^n := by
  have hi : i = fun _ => Scalar.label := funext fun _ => Scalar.unique_label _
  subst i
  let d (j : u.terms Scalar.label) := ‖u.weight Scalar.label j‖ * A.C_chan (u.atom Scalar.label j)
  have ht := Fintype.prod_sum (fun _ : Fin n => d)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at ht
  simpa only [coefficientCost,d,norm_prod,Finset.prod_mul_distrib] using ht.symm

theorem excluded_physical_mixture (b : FullBoundary (Gaussian.hierarchy p) D)
    (hp : 8 < p) (u : Shell.Mixing (Index Scalar.rank) FullChannelIdx4D) :
    ¬ ∀ (n : ℕ) (i : Fin n → Index Scalar.rank),
      D i = ∑ a : (k : Fin n) → u.terms (i k),
        (∏ k, u.weight (i k) (a k)) •
          pull (W A r n (fun k => u.atom (i k) (a k))) := by
  intro e
  apply hp.not_ge
  apply (exponential_cost_iff b).mp
  let d (j : u.terms Scalar.label) := ‖u.weight Scalar.label j‖ * A.C_chan (u.atom Scalar.label j)
  refine ⟨max 1 (∑ j, d j),le_max_left ..,?_⟩
  intro n i
  refine ⟨S,M,θ,A,r,((k : Fin n) → u.terms (i k)),inferInstance,
    (fun a k => u.atom (i k) (a k)),(fun a => ∏ k, u.weight (i k) (a k)),?_,e n i⟩
  rw [mixing_cost]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (zero_le_one.trans (A.hC_chan_ge_one _))) (le_max_right ..) _

end AllSectors

#print axioms AllSectors.grid_cost
#print axioms AllSectors.cost_lower_bound
#print axioms AllSectors.exponential_cost_iff
#print axioms AllSectors.mixing_cost
#print axioms AllSectors.excluded_physical_mixture

end AperantonAudit

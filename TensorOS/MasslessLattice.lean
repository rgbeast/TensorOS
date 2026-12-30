module

public import TensorOS.MasslessUpper

@[expose] public section

/-!
# A matching lower bound on arbitrarily large four-dimensional grids
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.Gaussian

open scoped InnerProductSpace
open MeasureTheory
open Scalar (rank label)
open Separated
variable {n m : ℕ}

open Finset
variable {x : Events n} {δ : ℝ}

lemma lattice (m : ℕ) : ∃ x : Events (m^4), Spacing x 1 ∧
    ∀ i j, ‖x i - x j‖ ≤ m := by
  let e := Fintype.equivOfCardEq (α := Fin (m^4)) (β := Fin 4 → Fin m) (by simp)
  let x : Events (m^4) := fun i a => ((e i a).val:ℝ)
  have hx (i : Fin (m^4)) (a : Fin 4) : 0 ≤ x i a ∧ x i a ≤ m :=
    ⟨Nat.cast_nonneg _,by unfold x; exact_mod_cast (e i a).isLt.le⟩
  refine ⟨x,⟨one_pos,le_rfl,?_⟩,?_⟩
  · intro i j hij
    obtain ⟨a,ha⟩ := Function.ne_iff.mp (e.injective.ne hij)
    apply le_trans _ (norm_le_pi_norm _ a)
    rw [Pi.sub_apply,Real.norm_eq_abs]
    rcases lt_or_gt_of_ne (Fin.val_injective.ne ha) with hl | hl
    · have hu : x i a + 1 ≤ x j a := by unfold x; exact_mod_cast hl
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have hu : x j a + 1 ≤ x i a := by unfold x; exact_mod_cast hl
      exact le_trans (by linarith) (le_abs_self _)
  · intro i j
    rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
    intro a
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hx i a,hx j a]

lemma rising (k r : ℕ) : k^r * k.factorial ≤ (k+r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc,Nat.factorial_succ,pow_succ',mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

lemma lower_power {k : ℕ} (h : 2*k = n) (d : ℝ) (hd : 0 ≤ d)
    (hc : ∀ i j, i ≠ j → d ≤ array x i j) :
    ((k:ℝ)*(d/2))^k ≤ moment (array x) := by
  apply le_trans _ (lower _ (k := k) (by simpa) d hd hc)
  rw [Fintype.card_fin,mul_pow,le_div_iff₀ (by positivity : 0 < (k.factorial:ℝ)),mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he : k+k = n := by omega
  exact_mod_cast (show k^k * k.factorial ≤ n.factorial by rw [← he]; exact rising k k)

theorem dense_grid (r : ℕ) (hr : 0 < r) :
    ∃ x : Events ((8*r)^4), Spacing x 1 ∧ (r:ℝ)^((8*r)^4) ≤ moment (array x) := by
  obtain ⟨x,hx,hdiam⟩ := lattice (8*r)
  let k := 2048*r^4
  have he : 2*k = (8*r)^4 := by unfold k; ring
  let d := (4*(8*(r:ℝ))^2)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hc (i j : Fin ((8*r)^4)) (h : i ≠ j) : d ≤ array x i j := by
    have hp : 0 < radiusSq (x j - x i) :=
      (sq_pos_of_pos (zero_lt_one.trans_le (hx.pair j i h.symm))).trans_le (radius_bounds _).1
    apply (inv_le_inv₀ (by positivity : 0 < 4*(8*(r:ℝ))^2) hp).mpr
    exact (radius_bounds _).2.trans (by push_cast at hdiam; gcongr; exact hdiam _ _)
  refine ⟨x,hx,le_trans ?_ (lower_power he d hd.le hc)⟩
  rw [← he,pow_mul]
  apply pow_le_pow_left₀ (sq_nonneg _)
  unfold d k
  push_cast
  field_simp
  nlinarith [pow_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) 4]

/-- Exceed any proposed exponential constant below the critical order. -/
theorem factorial_obstruction (p q : ℕ) (hp : 4*q < p)
    (C : ℝ) (hc : 1 ≤ C) :
    ∃ (n : ℕ) (x : Events n), 0 < n ∧ Spacing x 1 ∧
      C^n * (n.factorial:ℝ)^q < |value p x| := by
  have hc' := zero_lt_one.trans_le hc
  obtain ⟨r,hr⟩ := exists_nat_gt (C * (8:ℝ)^(4*q))
  have hpos : 0 < r := by exact_mod_cast (show (0:ℝ) < r from lt_trans (by positivity) hr)
  let n := (8*r)^4
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨x,hx,hg⟩ := dense_grid r hpos
  have hpow : C * (n:ℝ)^q < (r:ℝ)^p := by
    calc
      _ = C * 8^(4*q) * (r:ℝ)^(4*q) := by unfold n; push_cast; rw [← pow_mul,mul_pow,mul_assoc]
      _ < r * (r:ℝ)^(4*q) := by gcongr
      _ = (r:ℝ)^(4*q+1) := (pow_succ' ..).symm
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hpos) hp
  refine ⟨n,x,hn,hx,?_⟩
  have hF : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  rw [value,abs_pow]
  calc
    _ ≤ C^n * ((n:ℝ)^n)^q := by gcongr
    _ = (C * (n:ℝ)^q)^n := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm]
    _ < ((r:ℝ)^p)^n := pow_lt_pow_left₀ hpow (by positivity) hn.ne'
    _ = ((r:ℝ)^n)^p := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (hg.trans (le_abs_self _)) p

/-- Two insertions suffice for the separate short-distance obstruction. -/
lemma near_pair (w : ℝ) (hw : 1 ≤ w) : ∃ x : Events 2, Spacing x w⁻¹ ∧
    w^2 / 8 ≤ moment (array x) := by
  have hp := zero_lt_one.trans_le hw
  let x : Events 2 := ![0,fun _ => w⁻¹]
  have h (i j : Fin 2) (he : i ≠ j) : ‖x i - x j‖ = w⁻¹ := by
    have hl : ‖(fun _ : Fin 4 => w⁻¹)‖ = w⁻¹ := by
      rw [pi_norm_const,Real.norm_eq_abs,abs_of_pos (by positivity)]
    fin_cases i <;> fin_cases j <;> simp_all [x]
  refine ⟨x,⟨by positivity,inv_le_one_of_one_le₀ hw,fun i j e => (h i j e).ge⟩,?_⟩
  have he := lower_power (x := x) (k := 1) rfl (4*(w⁻¹)^2)⁻¹ (by positivity) (by
    intro i j hij
    have hr := radius_bounds (x j - x i)
    rw [h j i hij.symm] at hr
    exact (inv_le_inv₀ (by positivity) ((sq_pos_of_pos (by positivity)).trans_le hr.1)).mpr hr.2)
  apply le_trans _ he
  push_cast
  field_simp
  norm_num

end TensorOS.Gaussian

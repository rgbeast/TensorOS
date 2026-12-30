module

public import TensorOS.MasslessWords
public import TensorOS.ChannelShell

@[expose] public section

/-!
# Packing a separated configuration in four dimensions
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

lemma radius_bounds (z : Point) : ‖z‖^2 ≤ radiusSq z ∧ radiusSq z ≤ 4 * ‖z‖^2 := by
  constructor
  · obtain ⟨a,ha⟩ := AxisGrid.maximal z
    rw [← ha,sq_abs]
    exact radius_coord z a
  · have h : ∀ a, (z a)^2 ≤ ‖z‖^2 := fun a => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z a : ‖z a‖ ≤ _) _
    simpa [radiusSq] using sum_le_sum (s := univ) fun a _ => h a

lemma sep_half (hs : Shell.EuclideanSep x δ) (i j : Fin n) (h : i ≠ j) :
    δ/2 ≤ ‖x i - x j‖ := by
  have hb := (radius_bounds (x i - x j)).2
  have ha : δ^2 ≤ radiusSq (x i - x j) := hs i j h
  nlinarith [norm_nonneg (x i - x j)]

private lemma floor_box {u v w : ℝ} (hw : 0 < w) (hv : 0 ≤ v)
    (h : ⌊u/w⌋₊ = ⌊v/w⌋₊) : u-v < w := by
  have h₁ := Nat.lt_floor_add_one (u/w)
  rw [h] at h₁
  have h₂ := Nat.floor_le (div_nonneg hv hw.le)
  linarith [(div_lt_iff₀ hw).mp h₁,(le_div_iff₀ hw).mp h₂]

/-- Count sites by injection into half-open cubes of side δ/2. -/
lemma within (hδ : 0 < δ) (hs : Shell.EuclideanSep x δ)
    (s : Finset (Fin n)) (z : Point) {d : ℝ} (hd : δ/2 ≤ d)
    (h : ∀ j ∈ s, ‖x j - z‖ ≤ d) :
    √(s.card : ℝ) ≤ (6*d/δ)^2 := by
  have hw := half_pos hδ
  have hp := hw.trans_le hd
  let u (j : s) (a : Fin 4) := x j a - z a + d
  have hu (j : s) (a : Fin 4) : 0 ≤ u j a ∧ u j a ≤ 2*d := by
    have hj := (norm_le_pi_norm (x j.val - z) a).trans (h _ j.property)
    rw [Real.norm_eq_abs,Pi.sub_apply,abs_le] at hj
    unfold u
    constructor <;> linarith
  let N := ⌊2*d/(δ/2)⌋₊ + 1
  let cell (j : s) (a : Fin 4) : Fin N :=
    ⟨⌊u j a/(δ/2)⌋₊,Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (hu j a).2 hw.le))⟩
  have hinj : Injective cell := by
    intro i j he
    apply Subtype.ext
    by_contra hne
    apply (sep_half hs _ _ hne).not_gt
    apply (pi_norm_lt_iff hw).mpr
    intro a
    have ha : ⌊u i a/(δ/2)⌋₊ = ⌊u j a/(δ/2)⌋₊ := congrArg Fin.val (congrFun he a)
    rw [Real.norm_eq_abs,Pi.sub_apply,abs_lt]
    have hi := floor_box hw (hu j a).1 ha
    have hj := floor_box hw (hu i a).1 ha.symm
    unfold u at hi hj
    constructor <;> linarith
  have hc : s.card ≤ N^4 := by simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hinj
  have hb : (N : ℝ) ≤ 6*d/δ := by
    unfold N
    push_cast
    have hq := Nat.floor_le (by positivity : 0 ≤ 2*d/(δ/2))
    apply (add_le_add_left hq 1).trans
    field_simp
    linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨sq_nonneg _,?_⟩
  rw [← pow_mul]
  exact (show (s.card : ℝ) ≤ (N : ℝ)^4 by exact_mod_cast hc).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 4)

lemma entry_nonneg (x : Events n) (i j : Fin n) : 0 ≤ array x i j :=
  inv_nonneg.mpr ((sq_nonneg _).trans (radius_bounds _).1)

private lemma increment {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (he : a + 1 = b) (h : √b * w ≤ 36*(δ⁻¹)^2) :
    72*(δ⁻¹)^2 * √a + w ≤ 72*(δ⁻¹)^2 * √b := by
  have hbp : 0 < b := by linarith
  have hl : (√a+√b)*w ≤ 72*(δ⁻¹)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (show a ≤ b by linarith)) hw]
  apply le_of_mul_le_mul_left _ (show 0 < √a+√b by positivity)
  have hq : (√a+√b) * (√b-√a) = 1 := by
    nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb]
  nlinarith only [hl,congrArg (fun u : ℝ => 72*(δ⁻¹)^2*u) hq]

lemma partial_row (hδ : 0 < δ) (hs : Shell.EuclideanSep x δ) (i : Fin n)
    (s : Finset (Fin n)) (hi : i ∉ s) :
    ∑ j ∈ s, array x i j ≤ 72*(δ⁻¹)^2 * √(s.card : ℝ) := by
  induction s using strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp
    obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun j => ‖x j - x i‖) h
    have hd := sep_half hs j i (ne_of_mem_of_not_mem hj hi)
    have hb := within hδ hs s (x i) hd hmax
    have he : √(s.card : ℝ) * array x i j ≤ 36*(δ⁻¹)^2 := by
      let z := x j - x i
      have hp : 0 < radiusSq z :=
        lt_of_lt_of_le (sq_pos_of_pos ((half_pos hδ).trans_le hd)) (radius_bounds z).1
      rw [array,covariance,← div_eq_mul_inv]
      apply (div_le_iff₀ hp).mpr
      apply hb.trans
      rw [show (6*‖z‖/δ)^2 = 36*(δ⁻¹)^2*‖z‖^2 by ring]
      exact mul_le_mul_of_nonneg_left (radius_bounds z).1 (by positivity)
    rw [← sum_erase_add _ _ hj]
    apply (add_le_add_left (ih (s.erase j) (erase_ssubset hj)
      (fun h => hi (mem_of_mem_erase h))) _).trans
    exact increment (by positivity) (by positivity) (entry_nonneg ..)
      (by exact_mod_cast card_erase_add_one hj) he

theorem row_bound (hδ : 0 < δ) (hs : Shell.EuclideanSep x δ) (i : Fin n) :
    ∑ j, array x i j ≤ 72*(δ⁻¹)^2 * √(n : ℝ) := by
  have hz : array x i i = 0 := by simp [array,covariance,radiusSq]
  rw [← sum_erase_add _ _ (mem_univ i),hz,add_zero]
  apply (partial_row hδ hs i (univ.erase i) (by simp)).trans
  have hcard : (univ.erase i).card ≤ n := by simp
  gcongr

end TensorOS.Gaussian

module

public import TensorOS.SmallRotations

@[expose] public section

/-!
# Resolution by translates of suffixes in four near-time directions
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace TensorOS
namespace View
variable {n : ℕ} {q B : ℝ} {ξ : Events n →L[ℝ] ℂ}

def suffix (n k : ℕ) (u : Point) : Events n := fun i => if k ≤ i.val then u else 0

lemma suffix_step (i : Fin n) (u : Point) :
    (Pi.single i u : Events n) = suffix n i u - suffix n (i.val+1) u := by
  funext j
  by_cases h : j = i
  · subst j; simp [suffix]
  rcases lt_or_gt_of_ne h with h'|h'
  · simp [suffix,h,show ¬ i.val ≤ j.val by omega,show ¬ i.val+1 ≤ j.val by omega]
  · simp [suffix,h,show i.val ≤ j.val by omega,show i.val+1 ≤ j.val by omega]

lemma suffix_end (n : ℕ) (u : Point) : suffix n n u = 0 := by
  funext j; simp [suffix]

lemma one_site (hB : 0 ≤ B) {u : Point} (h : ∀ i : Fin n, ‖ξ (suffix n i u)‖ ≤ B)
    (i : Fin n) : ‖ξ (Pi.single i u)‖ ≤ 2*B := by
  have h' : ‖ξ (suffix n (i.val+1) u)‖ ≤ B := by
    by_cases hi : i.val + 1 < n
    · exact h ⟨_,hi⟩
    rw [show i.val+1 = n by omega,suffix_end,map_zero,norm_zero]
    exact hB
  rw [suffix_step,map_sub,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h i) h')

lemma one_axis (hq : 0 < q) (hu : q ≤ 1) (hB : 0 ≤ B)
    (h : ∀ (i : Fin n) (j : Fin 4), ‖ξ (suffix n i (ray (turn q j)))‖ ≤ B)
    (i : Fin n) (j : Fin 4) : ‖ξ (Pi.single i (axis j))‖ ≤ 4 * B / q := by
  have he (k : Fin 4) := one_site hB (fun i => h i k) i
  have h0 := he 0
  rw [ray_zero] at h0
  rw [le_div_iff₀ hq]
  cases j using Fin.cases with
  | zero => nlinarith [(mul_le_of_le_one_right (norm_nonneg (ξ (Pi.single i (axis 0)))) hu)]
  | succ j =>
    let c := Real.cos (Real.arcsin q)
    have hc : ‖c‖ ≤ 1 := Real.abs_cos_le_one _
    have hv : q • axis j.succ = ray (turn q j.succ) - c • axis 0 := by
      rw [ray_succ hq.le hu,add_sub_cancel_left]
    have ht := congrArg (fun x => ξ (Pi.single i x)) hv
    simp only [Pi.single_smul',Pi.single_sub,map_smul,map_sub] at ht
    rw [mul_comm,← Real.norm_of_nonneg hq.le,← norm_smul,ht]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,show 4*B = 2*B+1*(2*B) by ring]
    exact add_le_add (he _) (mul_le_mul hc h0 (norm_nonneg _) zero_le_one)

lemma norm_from_axes (hB : 0 ≤ B)
    (h : ∀ (i : Fin n) (j : Fin 4), ‖ξ (Pi.single i (axis j))‖ ≤ B) :
    ‖ξ‖ ≤ n * 4 * B := by
  apply ξ.opNorm_le_bound (by positivity)
  intro x
  have he : x = ∑ i : Fin n, ∑ j : Fin 4, x i j • (Pi.single i (axis j) : Events n) := by
    have hs (i : Fin n) : x i = ∑ j : Fin 4, x i j • axis j := by
      funext l
      simp [Finset.sum_apply,axis,Pi.single_apply]
    have ht (i : Fin n) :
        (Pi.single i (x i) : Events n) = ∑ j : Fin 4, x i j • (Pi.single i (axis j) : Events n) := by
      let e := ContinuousLinearMap.single ℝ (fun _ : Fin n => Point) i
      change e (x i) = ∑ j, x i j • e (axis j)
      conv_lhs => rw [hs i]
      rw [map_sum]; simp only [map_smul]
    simp_rw [← ht]
    funext i
    rw [Finset.sum_apply,Fintype.sum_pi_single]
  calc
    _ = ‖∑ i : Fin n, ∑ j : Fin 4, x i j • ξ (Pi.single i (axis j))‖ := by
      conv_lhs => rw [he]
      simp only [map_sum,map_smul]
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin 4, ‖x‖*B := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum; intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum; intro j _
      rw [norm_smul]
      exact mul_le_mul ((norm_le_pi_norm (x i) j).trans (norm_le_pi_norm x i)) (h i j)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem select (hn : 0 < n) (hq : 0 < q) (hu : q ≤ 1) (ξ : Events n →L[ℝ] ℂ) :
    ∃ k : ℕ, k < n ∧ ∃ j : Fin 4,
      ‖ξ‖ ≤ (16*n*q⁻¹) * ‖ξ (suffix n k (ray (turn q j)))‖ := by
  let f := fun p : Fin n × Fin 4 => ‖ξ (suffix n p.1 (ray (turn q p.2)))‖
  obtain ⟨⟨i,j⟩,_,hm⟩ := Finset.exists_max_image Finset.univ f
    ⟨(⟨0,hn⟩,0),Finset.mem_univ _⟩
  have hB : 0 ≤ f (i,j) := norm_nonneg _
  have h : ∀ a b, ‖ξ (suffix n (a : Fin n).val (ray (turn q b)))‖ ≤ f (i,j) :=
    fun a b => hm (a,b) (Finset.mem_univ _)
  refine ⟨i.val,i.isLt,j,(norm_from_axes (by positivity) (one_axis hq hu hB h)).trans_eq ?_⟩
  unfold f; dsimp; ring

end View

end TensorOS

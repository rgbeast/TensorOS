module

public import TensorWightman.BoundaryPowers

@[expose] public section

/-!
# Explicit boundary estimate for a distributional ray

The differential inequalities below adapt BoundaryPowers in
TensorWightman v1.0.0, Apache-2.0. We retain a numerical bound and use
only the first N+1 directional derivatives of one test.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Rates
open BoundaryPowers
variable {I E : Type} {F : I → E → ℝ → ℂ} {D : E → E}
variable {A B C : ℝ} {N : ℕ} {f : E}

def Odd (F : I → E → ℝ → ℂ) (N : ℕ) (f : E) (C : ℝ) :=
  ∀ i s, 0 < s → s ≤ 1 → ‖F i f (s^2)‖ ≤ C / s^(2*N+1)

theorem Odd.reduce (ha : Odd F (N+1) f A) (hb : Odd F (N+1) (D f) B)
    (he : Equation F D) (hA : 0 ≤ A) (hB : 0 ≤ B) : Odd F N f (A+2*B) := by
  let C := A + 2 * B
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  intro i s hs hs'
  let m := 2*N
  let u (x : ℝ) := F i f ((1-x)^2)
  let v (x : ℝ) := C / (1-x)^(m+1)
  have pos {x} (hx : x ∈ Icc 0 (1-s)) : 0 < 1-x := by linarith [hx.2]
  choose d hd hn using fun x (hx : x ∈ Icc 0 (1-s)) => he.square i f (pos hx)
  have hu (x) (hx : x ∈ Icc 0 (1-s)) : HasDerivAt u (deriv u x) x :=
    (hd x hx).differentiableAt.hasDerivAt
  have hv (x) (hx : x ∈ Icc 0 (1-s)) : HasDerivAt v (C * (m+1:ℕ) / (1-x)^(m+2)) x :=
    barrier C m (pos hx)
  have h0 : ‖u 0‖ ≤ v 0 := by
    have e : ‖F i f 1‖ ≤ A := by simpa using! ha i 1 zero_lt_one le_rfl
    simpa [u,v] using! e.trans (show A ≤ C from le_add_of_nonneg_right (by positivity))
  have hb' (x) (hx : x ∈ Ico 0 (1-s)) : ‖deriv u x‖ ≤ C * (m+1:ℕ) / (1-x)^(m+2) := by
    have hxx := Ico_subset_Icc_self hx
    have hp := pos hxx
    rw [(hd x hxx).deriv,hn x hxx]
    apply (mul_le_mul_of_nonneg_left (hb i _ hp (sub_le_self _ hx.1)) (by positivity)).trans
    have e : 2*(N+1)+1 = m+2+1 := by dsimp only [m]; omega
    rw [e,pow_succ _ (m+2),mul_assoc,← div_div]
    have hm : (1:ℝ) ≤ (m+1:ℕ) := Nat.one_le_cast.mpr (by omega)
    have hc : 2*B ≤ C * (m+1:ℕ) :=
      (le_add_of_nonneg_left hA).trans (le_mul_of_one_le_right hC hm)
    have hn' : (1-x) * (B / (1-x)^(m+2) / (1-x)) = B / (1-x)^(m+2) :=
      mul_div_cancel₀ _ hp.ne'
    rw [hn',← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (by positivity)
  have hf := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := u) (B := v)
    (fun x hx => (hu _ hx).continuousAt.continuousWithinAt)
    (fun x hx => (hu _ (Ico_subset_Icc_self hx)).hasDerivWithinAt) h0
    (fun x hx => (hv _ hx).continuousAt.continuousWithinAt)
    (fun x hx => (hv _ (Ico_subset_Icc_self hx)).hasDerivWithinAt) hb'
    (right_mem_Icc.mpr (sub_nonneg.mpr hs'))
  simpa only [u,v,sub_sub_cancel,m] using! hf

theorem Odd.last (ha : Odd F 0 f A) (hb : Odd F 0 (D f) B)
    (he : Equation F D) (hB : 0 ≤ B) :
    ∀ i s, 0 < s → s ≤ 1 → ‖F i f s‖ ≤ A+2*B := by
  intro i s hs hs'
  have ha' : ‖F i f 1‖ ≤ A := by simpa using! ha i 1 zero_lt_one le_rfl
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hr' : r ≤ 1 := Real.sqrt_le_one.mpr hs'
  let u (x : ℝ) := F i f ((1-x)^2)
  have pos {x} (hx : x ∈ Icc 0 (1-r)) : 0 < 1-x := by linarith [hx.2]
  choose d hd hn using fun x (hx : x ∈ Icc 0 (1-r)) => he.square i f (pos hx)
  have hu (x) (hx : x ∈ Icc 0 (1-r)) :
      HasDerivWithinAt u (deriv u x) (Icc 0 (1-r)) x :=
    (hd x hx).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hb' (x) (hx : x ∈ Ico 0 (1-r)) : ‖deriv u x‖ ≤ 2*B := by
    have hxx := Ico_subset_Icc_self hx
    have hp := pos hxx
    rw [(hd x hxx).deriv,hn x hxx]
    apply (mul_le_mul_of_nonneg_left (hb i _ hp (sub_le_self _ hx.1)) (by positivity)).trans
    simp only [mul_zero,zero_add,pow_one,mul_assoc,mul_div_cancel₀ _ hp.ne']
    exact le_rfl
  have hf := norm_image_sub_le_of_norm_deriv_le_segment' hu hb' (1-r)
    (right_mem_Icc.mpr (sub_nonneg.mpr hr'))
  simp only [u,sub_sub_cancel,sub_zero,r,Real.sq_sqrt hs.le,one_pow] at hf
  have hl := hf.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ hr.le))
  have hlast := norm_add_le (F i f s - F i f 1) (F i f 1)
  rw [sub_add_cancel] at hlast
  exact hlast.trans ((add_le_add hl ha').trans_eq (add_comm _ _))

lemma iterate_bound (he : Equation F D) (hc : 0 ≤ C)
    (h : ∀ k ≤ N+1, Odd F N ((D^[k]) f) C) :
    ∀ i s, 0 < s → s ≤ 1 → ‖F i f s‖ ≤ 3^(N+1)*C := by
  induction N generalizing C with
  | zero =>
    intro i s hs hu
    have hb : Odd F 0 (D f) C := h 1 le_rfl
    apply ((h 0 (Nat.zero_le _)).last hb he hc i s hs hu).trans
    exact le_of_eq (by ring)
  | succ n ih =>
    have h' (k : ℕ) (hk : k ≤ n+1) : Odd F n ((D^[k]) f) (C+2*C) := by
      apply (h k (by omega)).reduce _ he hc hc
      have hu := h (k+1) (by omega)
      rw [Function.iterate_succ_apply'] at hu
      exact hu
    intro i s hs hu
    exact (ih (by positivity : 0 ≤ C+2*C) h' i s hs hu).trans_eq (by ring)

theorem limit_bound (he : Equation F D) (hc : 0 ≤ C)
    (h : ∀ k ≤ N+1, ∀ i t, 0 < t → t ≤ 1 → ‖F i ((D^[k]) f) t‖ ≤ C / t^N)
    {z : ℂ} (i : I) (ht : Tendsto (F i f) (𝓝[>] 0) (𝓝 z)) :
    ‖z‖ ≤ 3^(N+1)*C := by
  have hh (k) (hk : k ≤ N+1) : Odd F N ((D^[k]) f) C := by
    intro j t hs hu
    apply (h _ hk _ _ (pow_pos hs 2) (pow_le_one₀ hs.le hu)).trans
    rw [← pow_mul,pow_succ]
    exact div_le_div_of_nonneg_left hc (by positivity) (mul_le_of_le_one_right (by positivity) hu)
  exact le_of_tendsto ht.norm (small_heights.mono fun s hs =>
    iterate_bound he hc hh i s hs.1 hs.2)

end Rates

end TensorOS

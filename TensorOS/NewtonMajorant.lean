module

public import TensorOS.ReflectionClass

@[expose] public section

/-!
# A product majorant for the joint Newton series

All factors are explicit. We allow a different radius in each
coordinate, including the degenerate case of an empty index type.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Newton
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {C : ℝ} {d : ℕ} {ρ : ι → ℝ}

def mass (d : ℕ) (ρ : ℝ) (m : ℕ) := 2 * ((m:ℝ)+1)^d * ρ^m

def envelope (d : ℕ) (ρ : ℝ) := 2 * (d.factorial:ℝ) * (1-ρ)⁻¹^(d+1)

lemma mass_nonneg {ρ : ℝ} (h : 0 ≤ ρ) (d m : ℕ) : 0 ≤ mass d ρ m := by
  unfold mass
  positivity

lemma choose_bound (m d : ℕ) :
    ((m:ℝ)+1)^d ≤ d.factorial * ((m+d).choose d : ℝ) := by
  have h := Nat.pow_sub_le_descFactorial (m+d) d
  rw [show m+d+1-d = m+1 by omega,Nat.descFactorial_eq_factorial_mul_choose] at h
  exact_mod_cast h

lemma mass_sum {r : ℝ} (hr : 0 ≤ r) (ht : r < 1) (d : ℕ) (s : Finset ℕ) :
    ∑ m ∈ s, mass d r m ≤ envelope d r := by
  have he : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr]
  have hh := (hasSum_choose_mul_geometric_of_norm_lt_one d he).mul_left (2*(d.factorial:ℝ))
  have hb := hh.summable.sum_le_tsum s (fun m _ => by positivity)
  rw [hh.tsum_eq,one_div,← inv_pow] at hb
  apply le_trans _ hb
  refine sum_le_sum fun m _ => ?_
  rw [mass]
  have hm := mul_le_mul_of_nonneg_right (choose_bound m d) (pow_nonneg hr m)
  linarith

def majorant (C : ℝ) (d : ℕ) (ρ : ι → ℝ) (m : ι → ℕ) :=
  C * ∏ i, mass d (ρ i) (m i)

lemma majorant_nonneg (hc : 0 ≤ C) (hr : ∀ i, 0 ≤ ρ i) (d : ℕ) (m : ι → ℕ) :
    0 ≤ majorant C d ρ m :=
  mul_nonneg hc (prod_nonneg fun i _ => mass_nonneg (hr i) _ _)

lemma majorant_sum (hc : 0 ≤ C) (hr : ∀ i, 0 ≤ ρ i) (ht : ∀ i, ρ i < 1)
    (d : ℕ) (s : Finset (ι → ℕ)) :
    ∑ m ∈ s, majorant C d ρ m ≤ C * ∏ i, envelope d (ρ i) := by
  let j := fun i => s.sup (fun m => m i)
  have hs : s ⊆ box j := fun m hm => mem_box.mpr fun i => le_sup (f := fun k => k i) hm
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => majorant_nonneg hc hr _ _)).trans
  simp only [majorant,← mul_sum]
  rw [box_prod j (fun i => mass d (ρ i))]
  apply mul_le_mul_of_nonneg_left _ hc
  exact Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => mass_nonneg (hr i) _ _)
    (fun i _ => mass_sum (hr i) (ht i) _ _)

theorem majorant_summable (hc : 0 ≤ C) (hr : ∀ i, 0 ≤ ρ i) (ht : ∀ i, ρ i < 1)
    (d : ℕ) : Summable (majorant C d ρ) :=
  summable_of_sum_le (majorant_nonneg hc hr d) (majorant_sum hc hr ht d)

theorem majorant_tsum (hc : 0 ≤ C) (hr : ∀ i, 0 ≤ ρ i) (ht : ∀ i, ρ i < 1)
    (d : ℕ) : ∑' m, majorant C d ρ m ≤ C * ∏ i, envelope d (ρ i) :=
  le_of_tendsto ((majorant_summable hc hr ht d).hasSum)
    (Eventually.of_forall (majorant_sum hc hr ht d))

def Growth (f : (ι → ℕ) → ℂ) (C : ℝ) (d : ℕ) :=
  0 ≤ C ∧ ∀ m, ‖multCoeff m f‖ ≤ C * ∏ i, ((m i:ℝ)+1)^d

lemma ClosedUnderCuts.growth {I : Type} {K : PairKernel I} {E : Ensemble}
    {A : ℝ} {b n : ℕ} {f : (ι → ℕ) → ℂ}
    (hc : ClosedUnderCuts K E) (h : ReflectionKernel K) (hb : RealBound E A b) (he : E ι n f) :
    Growth f (Balance.constant A b n (Fintype.card ι) * 6^Balance.degree b n (Fintype.card ι))
      (Balance.degree b n (Fintype.card ι)) := by
  have h0 := Balance.constant_pos A b n (Fintype.card ι)
  refine ⟨by positivity,fun m => ?_⟩
  let M := ∏ i, (m i+1)
  have hp : 1 ≤ M := one_le_prod fun i _ => Nat.succ_pos _
  have hm (i : ι) : m i ≤ M := (Nat.le_succ _).trans
    (single_le_prod (f := fun j => m j+1) (fun _ _ => Nat.succ_pos _) (mem_univ i))
  apply (hc.polynomial h hb he hm).trans
  rw [mul_assoc,Finset.prod_pow,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ h0.le
  apply pow_le_pow_left₀ (by positivity)
  have hh : (1:ℝ) ≤ M := by exact_mod_cast hp
  unfold M at hh ⊢
  push_cast at hh ⊢
  linarith

end Newton

end TensorOS

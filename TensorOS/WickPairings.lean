module

public import TensorOS.WickMasks

@[expose] public section

/-!
# Wick moments and the sum over labelled oriented pairs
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

open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

def difference (C : I → I → ℝ) (k : ℕ) := ∑ m, sign m * (quadratic C m)^k

def moment (C : I → I → ℝ) : ℝ :=
  let n := Fintype.card I
  if 2*(n/2) = n then difference C (n/2) / (n/2).factorial else 0

lemma difference_expand (C : I → I → ℝ) (k : ℕ) :
    difference C k = ∑ b : Edges k I, ∑ m, sign m * monomial C m b := by
  simp only [difference,expand,mul_sum]
  rw [sum_comm]

lemma cancels_below (C : I → I → ℝ) (h : 2*k < Fintype.card I) : difference C k = 0 := by
  rw [difference_expand]
  apply sum_eq_zero
  intro b _
  apply cancel
  intro he
  apply h.not_ge
  simpa [mul_comm] using Fintype.card_le_of_surjective b he

lemma moment_even (C : I → I → ℝ) (h : 2*k = Fintype.card I) :
    moment C = difference C k / k.factorial := by
  have he : Fintype.card I / 2 = k := by omega
  simp [moment,he,h]

lemma pairing_sum (C : I → I → ℝ) (h : 2*k = Fintype.card I) :
    difference C k = ∑ b : (Fin k × Bool) ≃ I,
      ∏ j, C (b (j,false)) (b (j,true)) / 2 := by
  have hc : Fintype.card (Fin k × Bool) = Fintype.card I := by simp [← h,mul_comm]
  classical
  let good := univ.filter (fun b : Edges k I => Bijective b)
  have hgood {b : Edges k I} (hb : b ∈ good) : Bijective b := (mem_filter.mp hb).2
  let M (b : Edges k I) := ∑ m, sign m * monomial C m b
  rw [difference_expand]
  calc
    _ = ∑ b ∈ good, M b := by
      refine (sum_subset (filter_subset _ _) fun b _ hb => cancel C b ?_).symm
      exact fun u => hb (mem_filter.mpr ⟨mem_univ _,(Fintype.bijective_iff_surjective_and_card b).mpr
        ⟨u,hc⟩⟩)
    _ = _ := by
      refine sum_bij (fun b hb => Equiv.ofBijective b (hgood hb)) (fun _ _ => mem_univ _)
        (fun _ _ _ _ he => congrArg DFunLike.coe he) ?_ ?_
      · intro e _
        exact ⟨e,mem_filter.mpr ⟨mem_univ _,e.bijective⟩,Equiv.ext fun _ => rfl⟩
      exact fun b hb => covered C b (hgood hb).2

omit [Fintype I] [DecidableEq I] in
lemma off_diagonal (b : Fin k × Bool ≃ I) (j : Fin k) :
    b (j,false) ≠ b (j,true) := b.injective.ne (by simp)

theorem lower (C : I → I → ℝ) (h : 2*k = Fintype.card I) (d : ℝ) (hd : 0 ≤ d)
    (hc : ∀ i j, i ≠ j → d ≤ C i j) :
    (Fintype.card I).factorial * (d/2)^k / (k.factorial : ℝ) ≤ moment C := by
  rw [moment_even C h,pairing_sum C h]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : Fintype.card (Fin k × Bool) = Fintype.card I := by simp [← h,mul_comm]
  calc
    _ = ∑ _ : Fin k × Bool ≃ I, ∏ _ : Fin k, (d/2) := by
      simp [Fintype.card_equiv (Fintype.equivOfCardEq he),he,div_pow]
    _ ≤ _ := by
      exact sum_le_sum fun b _ => prod_le_prod₀
        (fun _ _ => by positivity) fun j _ => div_le_div_of_nonneg_right
          (hc _ _ (off_diagonal b j)) (by norm_num)

end TensorOS.Gaussian

module

public import TensorOS.SafeChart
public import TensorOS.FullDensity

@[expose] public section

/-!
# A uniform pointwise estimate from reflected diagonal readings

The reflection bound controls a vacuum entry in a positive chart.
The explicit order bound prevents a loss of arbitrary arity dependence
when the charts are pulled back.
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

open Gaps Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} {S : Distributions r} {T : Set Tag}
variable {C δ : ℝ} {b m : ℕ}

/-- A real pointwise estimate on all pairwise distinct configurations,
uniform in arity and polarization on each finite set of species. -/
def DensityGrowth (S : Distributions r) : Prop :=
  ∀ T : Set Tag, T.Finite → ∃ (D : ℝ) (a b : ℕ), 0 < D ∧
    ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → Index r, (∀ j, i j ∈ components r T) →
      Estimate (densityOf S i) ((D * (n:ℝ)^a)^n) (n*b)

namespace SafeChart

lemma read_positive (u : Normalized S) (e : E1 S) (p : E2 S)
    (i : Fin n → Index r) {y : Events n} (hd : 0 < δ)
    (hs : Safe δ (fun j => up y j 0)) (hc : 0 < C)
    (h : ‖recovered S (joined i i) (glue (up y) (up y))‖ ≤
        (C * (n * Sites.size ‖up y‖ δ)^b)^(n+n)) :
    ‖recovered S i y‖ ≤ (C * (n * Sites.size ‖up y‖ δ)^b)^n := by
  have ho := p.ordered u e
  have hy := positive hd hs
  have hh := (Sites.dominated ho u e.translation p i hy).trans h
  have hp : 0 < Sites.size ‖up y‖ δ := zero_lt_one.trans_le (Sites.size_one (norm_nonneg _) hd)
  have hy' : y ∈ chronological n := by
    intro a c hac
    have ht := hy.1 hac
    simp only [up,Pi.add_apply,time_time] at ht
    linarith
  rw [pow_add,← sq] at hh
  rw [← ho.translate e.translation i hy' (time (‖y‖+1))]
  exact le_of_sq_le_sq hh (by positivity)

lemma sum_bound (P : Chart n) (i : Fin n → Index r) (hi : ∀ j, i j ∈ components r T)
    (hp : ∀ t ∈ T, r t ≤ m) (x : Events n) {B : ℝ} (hb : 0 ≤ B)
    (he : ∀ j : Fin n → Index r, (∀ k, j k ∈ components r T) →
        ‖recovered S j (P.place x)‖ ≤ B) :
    ‖P.value (recovered S) i x‖ ≤ (4^m)^n * B := by
  unfold Chart.value
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Indices i, B := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (P.proper.tensor_cost i j)).trans
        (he _ (fun k => components.reindexed hi j (P.perm k)))
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (components.count hi hp) hb

end SafeChart

open SafeChart

theorem ReflectedGrowth.density (g : ReflectedGrowth S)
    (u : Normalized S) (e : E1 S) (p : E2 S) (s : E3 S) : DensityGrowth S := by
  intro T ht
  obtain ⟨C,b,hc,h⟩ := g T ht
  obtain ⟨m,hm⟩ := (ht.image r).bddAbove
  refine ⟨4^m * (C * 24^b),3*b,b,by positivity,?_⟩
  intro n hn i hi x δ hx
  obtain ⟨P,hP⟩ := Chart.quantitative hn x hx
  obtain ⟨hd,hd'⟩ := limits hn hx
  rw [← twice] at hP
  have hs := safe hd' hP
  have hmem : x ∈ P.patch := hP.strict (by positivity)
  rw [densityOf,fromOrdered_chart (p.ordered u e) e s P i hmem]
  have hp : ∀ t ∈ T, r t ≤ m := fun t h => hm (mem_image_of_mem r h)
  have hz : 0 < Sites.size ‖up (P.place x)‖ (height n δ) :=
    zero_lt_one.trans_le (Sites.size_one (norm_nonneg _) hd)
  apply (sum_bound P i hi hp x (by positivity : 0 ≤
    (C * (n * Sites.size ‖up (P.place x)‖ (height n δ))^b)^n)
    (fun j hj => read_positive u e p j hd hs hc (h hn hd hd' j hj _ hs))).trans
  have hv := budget hn hx P
  calc
    _ ≤ ((4:ℝ)^m)^n * (C * (24 * (n:ℝ)^3 * ((1+‖x‖)/δ))^b)^n := by gcongr
    _ = _ := by
      rw [mul_pow (24 * _),mul_pow (24:ℝ),← pow_mul (n:ℝ),Nat.mul_comm n b,pow_mul]
      simp only [mul_pow]
      ring

end TensorOS

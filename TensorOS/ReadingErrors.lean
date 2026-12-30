module

public import TensorOS.ReadingGrowth

@[expose] public section

/-!
# The growth test tolerates bounded absolute errors

This concerns only the growth condition. It says nothing about
reconstructing the hierarchy uniquely from noisy observations.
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

open RealDiagonal
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r}
variable {Y Z : Readings r} {ε : ℝ}

/-- A global absolute error on the measured entries. -/
def GridError (Y Z : Readings r) (ε : ℝ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (i : Fin n → Index r), ∀ t ∈ grid n,
    ∀ k, |Y i t k - Z i t k| ≤ ε

lemma GridError.symm (h : GridError Y Z ε) : GridError Z Y ε := by
  intro n hn i t ht k
  rw [abs_sub_comm]
  exact h hn i t ht k

lemma RealDiagonal.one_le_budget {n : ℕ} (t : Target n) (hn : 0 < n) :
    1 ≤ budget t :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn)
    (Sites.size_one (norm_nonneg _) t.property.1)

/-- The power of the budget is unchanged. Only the common base grows. -/
lemma absorb_error (hε : 0 ≤ ε) (C : ℕ) :
    ∃ K : ℕ, ∀ {m : ℕ} {w y z : ℝ}, 0 < m → 1 ≤ w → |y-z| ≤ ε →
      y ≤ (((C:ℝ)+1)*w)^m → z ≤ (((K:ℝ)+1)*w)^m := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((1+ε)*(C+1:ℝ))
  refine ⟨K,?_⟩
  intro m w y z hm hw hz hy
  have hv : 1 ≤ (((C:ℝ)+1)*w)^m :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) hw)
  calc
    z ≤ (((C:ℝ)+1)*w)^m + ε := by linarith [(abs_le.mp hz).1]
    _ ≤ (1+ε) * (((C:ℝ)+1)*w)^m := by nlinarith
    _ ≤ (1+ε)^m * (((C:ℝ)+1)*w)^m :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) hm.ne') (by positivity)
    _ ≤ _ := by
      rw [← mul_pow,← mul_assoc]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (hK.trans (lt_add_one _)).le (by positivity)) _

theorem UniformReadings.transfer (g : UniformReadings Y)
    (hε : 0 ≤ ε) (he : GridError Y Z ε) : UniformReadings Z := by
  intro T ht
  obtain ⟨C,b,hc⟩ := g T ht
  obtain ⟨K,hK⟩ := absorb_error hε C
  exact ⟨K,b,fun hn i hi t ht k => hK (by omega) (one_le_pow₀ (one_le_budget t hn))
    (he hn i t ht k) (hc hn i hi t ht k)⟩

theorem FrequentReadings.transfer (g : FrequentReadings Y)
    (hε : 0 ≤ ε) (he : GridError Y Z ε) : FrequentReadings Z := by
  intro T ht
  obtain ⟨C,b,hc⟩ := g T ht
  obtain ⟨K,hK⟩ := absorb_error hε C
  refine ⟨K,b,?_⟩
  intro n hn i hi t ht
  exact (hc hn i hi t ht).mono fun k h => hK (by omega) (one_le_pow₀ (one_le_budget t hn))
    (he hn i t ht k) h

theorem perturbed_uniform_iff (h : Basic S) (P : ProbeFamily)
    (hε : 0 ≤ ε) (he : GridError (readings P S) Z ε) :
    UniformReadings Z ↔ OriginalGrowth S :=
  ⟨fun u => (uniform_readings_iff h P).mp (u.transfer hε he.symm),
    fun g => ((uniform_readings_iff h P).mpr g).transfer hε he⟩

theorem perturbed_frequent_iff (h : Basic S) (P : ProbeFamily)
    (hε : 0 ≤ ε) (he : GridError (readings P S) Z ε) :
    FrequentReadings Z ↔ OriginalGrowth S :=
  ⟨fun u => (frequent_readings_iff h P).mp (u.transfer hε he.symm),
    fun g => ((frequent_readings_iff h P).mpr g).transfer hε he⟩

end TensorOS

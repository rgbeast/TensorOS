module

public import TensorOS.ReadingErrors

@[expose] public section

/-!
# A growth criterion with integer thresholds and readings

The interpretation of integer readings is different from germ
determination. Here one tests a bound, without inferring the exact
distribution from its integer parts.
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

/-- The entries have unit resolution. Their magnitudes are unbounded. -/
def IntegerGrowth (P : ProbeFamily) (S : Distributions r) : Prop :=
  ∀ T : Set Tag, T.Finite → ∃ (C b : ℕ), ∀ {n : ℕ}, 0 < n →
    ∀ i : Fin n → Index r, (∀ j, i j ∈ components r T) →
    ∀ t ∈ grid n, ∀ k, ⌊‖S (joined i i) (P.test t k)‖⌋₊ ≤
      (C * ⌈budget t⌉₊ ^ b)^(n+n)

def rounded (P : ProbeFamily) (S : Distributions r) : Readings r :=
  fun i t k => ⌊readings P S i t k⌋₊

lemma rounded_error (P : ProbeFamily) (S : Distributions r) :
    GridError (readings P S) (rounded P S) 1 := by
  intro n hn i t ht k
  have hv : 0 ≤ readings P S i t k := norm_nonneg _
  unfold rounded
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hv))]
  linarith [Nat.lt_floor_add_one (readings P S i t k)]

lemma integer_uniform_iff (P : ProbeFamily) (S : Distributions r) :
    IntegerGrowth P S ↔ UniformReadings (rounded P S) := by
  constructor
  · intro g T ht
    obtain ⟨C,b,hc⟩ := g T ht
    refine ⟨C*2^b,b,?_⟩
    intro n hn i hi t ht k
    have he : rounded P S i t k ≤ ((C:ℝ) * (⌈budget t⌉₊ : ℝ)^b)^(n+n) := by
      unfold rounded readings
      exact_mod_cast hc hn i hi t ht k
    have hu := one_le_budget t hn
    have hd : (⌈budget t⌉₊ : ℝ) ≤ 2 * budget t :=
      (Nat.ceil_lt_add_one (by linarith : 0 ≤ budget t)).le.trans (by linarith)
    apply he.trans
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ (C:ℝ) * (2 * budget t)^b := by gcongr
      _ ≤ _ := by
        rw [mul_pow, ← mul_assoc]
        push_cast
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  · intro g T ht
    obtain ⟨C,b,hc⟩ := g T ht
    refine ⟨C+1,b,?_⟩
    intro n hn i hi t ht k
    have hu := budget_pos t hn
    have he : rounded P S i t k ≤
        (((C:ℝ)+1) * (⌈budget t⌉₊ : ℝ)^b)^(n+n) := by
      apply (hc hn i hi t ht k).trans
      have hv := Nat.le_ceil (budget t)
      gcongr
    unfold rounded readings at he
    exact_mod_cast he

/-- OS II growth can be tested by natural-number inequalities on a
countable dictionary for each word. No cluster axiom is required. -/
theorem integer_growth_iff (h : Basic S) (P : ProbeFamily) :
    IntegerGrowth P S ↔ OriginalGrowth S :=
  (integer_uniform_iff P S).trans (perturbed_uniform_iff h P zero_le_one (rounded_error P S))

open ComponentData (Kernels WightmanAxioms)

theorem tensor_os_integer (e : Euclidean S) (P : ProbeFamily) (g : IntegerGrowth P S) :
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B ∧ OutputGrowth B :=
  tensor_os_original e ((integer_growth_iff e.basic P).mp g)

end TensorOS

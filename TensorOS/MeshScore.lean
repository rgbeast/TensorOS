module

public import TensorOS.MeshCriterion

@[expose] public section

/-!
# One stable integer for each finite mesh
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

namespace RealDiagonal.Mesh

open scoped Classical
variable {Tag : Type} {r : Tag → ℕ} {T : Set Tag}
variable {k m j a b : ℕ} {e : Entry r}

/-- One natural parameter bounds both constants. -/
def Fits (T : Set Tag) (k : ℕ) (y : Entry r → Fin (m+1)) (a : ℕ) :=
  ∀ e ∈ entries r T k, (y e).val ≤ threshold a a e

lemma weight_pos (h : e ∈ entries r T k) : 1 ≤ ⌈budget e.2.2⌉₊ := by
  have hu := (one_le_budget _ h.1.1).trans (Nat.le_ceil (budget e.2.2))
  exact_mod_cast hu

lemma threshold_mono (h : e ∈ entries r T k) {c d : ℕ}
    (ha : a ≤ c) (hb : b ≤ d) : threshold a b e ≤ threshold c d e := by
  have hw := weight_pos h
  unfold threshold
  gcongr

lemma le_threshold (h : e ∈ entries r T k) : a ≤ threshold a b e := by
  have hn : 1 ≤ e.1 := h.1.1
  have hw := one_le_pow₀ (weight_pos h) (n := b)
  by_cases ha : a = 0
  · exact ha ▸ Nat.zero_le _
  have hm : 1 ≤ a := by omega
  have hu : a ≤ a*⌈budget e.2.2⌉₊^b := by simpa using Nat.mul_le_mul_left a hw
  exact hu.trans (le_self_pow₀ (hm.trans hu) (by omega))

lemma threshold_add (h : e ∈ entries r T k) :
    threshold a a e + b ≤ threshold (a+b) (a+b) e := by
  have hn : 1 ≤ e.1 := h.1.1
  calc
    _ ≤ threshold a (a+b) e + threshold b (a+b) e :=
      Nat.add_le_add (threshold_mono h le_rfl (Nat.le_add_right _ _)) (le_threshold h)
    _ ≤ _ := by
      unfold threshold
      rw [add_mul]
      exact pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (by omega)

lemma fits_cap (T : Set Tag) (k : ℕ) (y : Entry r → Fin (m+1)) :
    Fits T k y m :=
  fun e he => (Nat.le_of_lt_succ (y e).isLt).trans (le_threshold he)

lemma fits_exists (T : Set Tag) (k : ℕ) (y : Entry r → Fin (m+1)) :
    ∃ a, Fits T k y a := ⟨m,fits_cap _ _ _⟩

/-- Least passing parameter. For finite species one can search 0 through
the cap, using just the integer table restricted to this finite level. -/
def score (T : Set Tag) (k : ℕ) (y : Entry r → Fin (m+1)) : ℕ :=
  Nat.find (fits_exists T k y)

theorem score_le_iff (T : Set Tag) (k : ℕ) (y : Entry r → Fin (m+1)) (a : ℕ) :
    score T k y ≤ a ↔ Fits T k y a := by
  refine ⟨fun h e he => ?_,Nat.find_min' (fits_exists T k y)⟩
  exact (Nat.find_spec (fits_exists T k y) e he).trans (threshold_mono he h h)

theorem score_le_cap (T : Set Tag) (k : ℕ) (y : Entry r → Fin (m+1)) :
    score T k y ≤ m := (score_le_iff _ _ _ _).mpr (fits_cap _ _ _)

/-- A one-sided entrywise error of size `b` adds at most `b` to the
score. The two tables may have different caps. -/
theorem score_stable {y : Entry r → Fin (m+1)} {z : Entry r → Fin (j+1)}
    (h : ∀ e ∈ entries r T k, (z e).val ≤ (y e).val + b) :
    score T k z ≤ score T k y + b := by
  have hy := (score_le_iff T k y _).mp le_rfl
  apply (score_le_iff _ _ _ _).mpr
  exact fun e he => (h e he).trans
    ((Nat.add_le_add_right (hy e he) _).trans (threshold_add he))

end RealDiagonal.Mesh
end TensorOS

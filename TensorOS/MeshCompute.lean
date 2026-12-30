module

public import TensorOS.GrowthScores

@[expose] public section

/-!
# Computing the growth score from a list of integer rows

Only the integer postprocessing is executable. The caller supplies all
rows, including their weights and capped measurements. Coverage of the
finite level is the hypothesis of the correctness theorem.
-/

namespace TensorOS.RealDiagonal.Mesh

/-- Length, rounded weight and capped reading, in that order. -/
abbrev Row := ℕ × ℕ × ℕ

def accepts (rows : List Row) (a : ℕ) : Bool :=
  rows.all fun (n,w,v) => decide (v ≤ (a * w^a)^(n+n))

/-- Reference implementation. Return the cutoff when nothing smaller
passes. A cutoff equal to the digit cap suffices for a complete list. -/
def scan (rows : List Row) (a : ℕ) : ℕ :=
  Nat.fold a (fun k _ j => if accepts rows j then j else k+1) 0

theorem scan_succ (rows : List Row) (a : ℕ) :
    scan rows (a+1) = if accepts rows (scan rows a) then scan rows a else a+1 := by
  unfold scan
  rw [Nat.fold_succ]

noncomputable section

open Set
variable {Tag : Type} {r : Tag → ℕ} {T : Set Tag} {k m : ℕ}
variable {y : Entry r → Fin (m+1)} {rows : List Row}

def encode (y : Entry r → Fin (m+1)) (e : Entry r) : Row :=
  (e.1, ⌈budget e.2.2⌉₊, (y e).val)

def Covers (rows : List Row) (T : Set Tag) (k : ℕ) (y : Entry r → Fin (m+1)) :=
  ∀ z, z ∈ rows ↔ ∃ e ∈ entries r T k, encode y e = z

theorem covers_exists (ht : T.Finite) (k : ℕ) (y : Entry r → Fin (m+1)) :
    ∃ rows, Covers rows T k y := by
  classical
  let A := (entries_finite r ht k).image (encode y)
  exact ⟨A.toFinset.toList, fun z => by rw [Finset.mem_toList,Set.Finite.mem_toFinset]; rfl⟩

theorem Covers.accepts_iff (h : Covers rows T k y) (a : ℕ) :
    accepts rows a = true ↔ score T k y ≤ a := by
  rw [accepts,List.all_eq_true,score_le_iff]
  constructor
  · intro hh e he
    exact of_decide_eq_true (hh _ ((h _).mpr ⟨e,he,rfl⟩))
  · intro hf z hz
    obtain ⟨e,he,rfl⟩ := (h z).mp hz
    exact decide_eq_true (hf e he)

theorem Covers.scan_min (h : Covers rows T k y) (a : ℕ) :
    scan rows a = min (score T k y) a := by
  induction a with
  | zero => simp [scan]
  | succ a ih =>
    rw [scan_succ, ih]
    by_cases ha : score T k y ≤ a
    · rw [min_eq_left ha,ite_eq_left ((h.accepts_iff _).mpr le_rfl),min_eq_left (by omega)]
    · rw [min_eq_right (by omega),ite_eq_right (mt (h.accepts_iff _).mp ha),min_eq_right (by omega)]

/-- Order and multiplicity of rows are immaterial. -/
theorem Covers.scan_eq (h : Covers rows T k y) : scan rows m = score T k y :=
  (h.scan_min m).trans (min_eq_left (score_le_cap _ _ _))

end
end TensorOS.RealDiagonal.Mesh

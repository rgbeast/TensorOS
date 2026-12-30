module

public import TensorOS.GramFeatures

@[expose] public section

/-!
# The left and right monomials in a joint Gram expansion
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Real NNReal ENNReal InnerProductSpace

namespace TensorOS.Gram

variable {ι J : Type} [Fintype ι] {n : ℕ}

abbrev Side (ι : Type) := ι ⊕ ι

def left : Side ι → Option ι := Sum.elim some (fun _ => none)
def right : Side ι → Option ι := Sum.elim (fun _ => none) some

def entry (x : V ι) (i : Option ι) := i.elim 1 x

def monomial (b : Fin n → Option ι) (x : V ι) := ∏ j, entry x (b j)

omit [Fintype ι] in
lemma compress (b : Fin n → Option ι) (s : Finset (Fin n)) :
    ∃ (k : ℕ) (a : Fin k → ι), ∀ x : V ι, (∏ j ∈ s, entry x (b j)) = ∏ j, x (a j) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,Fin.elim0,fun x => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨k,a,ha⟩ := ih
    cases he : b i with
    | none =>
      exact ⟨k,a,fun x => by rw [Finset.prod_insert hi,ha,he]; exact one_mul _⟩
    | some u =>
      exact ⟨k+1,Fin.cons u a,fun x => by
        rw [Finset.prod_insert hi,ha,he,Fin.prod_univ_succ]
        simp [entry]⟩

lemma moment_le (b : Fin n → Option ι) (s : Finset J) (c : J → ℝ) {x : J → V ι}
    (hx : ∀ j, x j ∈ Region ι) :
    ‖∑ j ∈ s, c j * monomial b (x j)‖ ≤ ‖∑ j ∈ s, c j • feature (x j)‖ := by
  obtain ⟨k,a,ha⟩ := compress b Finset.univ
  refine le_trans (le_of_eq ?_) (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (∑ j ∈ s, c j • feature (x j) : Space ι) ⟨k,a⟩)
  congr 1
  rw [lp.coeFn_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,coordinate (hx j),monomial,ha]

open scoped Classical in
def axis : Side ι → V ι × V ι :=
  Sum.elim (fun i => (Pi.single i 1,0)) (fun i => (0,Pi.single i 1))

lemma axis_norm (i : Side ι) : ‖axis i‖ ≤ 1 := by
  classical
  have h (j : ι) : ‖(Pi.single j 1 : V ι)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    rw [Pi.single_apply]
    split <;> simp
  cases i <;> simp [axis,Prod.norm_def,h]

lemma split (x y : V ι) (d : ℝ) :
    (d • x,d • y) = ∑ i : Side ι, (entry x (left i) * entry y (right i)) • d • axis i := by
  classical
  rw [Fintype.sum_sum_type]
  ext k <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,axis,left,right,entry,
    Pi.single_apply,mul_ite,mul_comm]

abbrev Form (ι : Type) [Fintype ι] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => V ι × V ι) ℝ

def cell (p : Form ι n) (d : ℝ) (a : Fin n → Side ι) := p fun j => d • axis (a j)

lemma cell_le (p : Form ι n) {d : ℝ} (hd : 0 ≤ d) (a : Fin n → Side ι) :
    ‖cell p d a‖ ≤ ‖p‖ * d^n := by
  refine (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hh (j : Fin n) : ‖d • axis (a j)‖ ≤ d := by
    rw [norm_smul,Real.norm_of_nonneg hd]
    exact mul_le_of_le_one_right hd (axis_norm _)
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _)
    (fun j _ => hh j)

lemma expand (p : Form ι n) (d : ℝ) (x y : V ι) :
    p (fun _ => (d • x,d • y)) =
      ∑ a : Fin n → Side ι, monomial (left ∘ a) x * monomial (right ∘ a) y * cell p d a := by
  rw [split x y d]
  let q (i : Side ι) := entry x (left i) * entry y (right i)
  refine (p.toMultilinearMap.map_sum (α := fun _ => Side ι)
    (fun _ i => q i • d • axis i)).trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  change p (fun j => q (a j) • d • axis (a j)) = _
  rw [p.map_smul_univ (fun j => q (a j)) (fun j => d • axis (a j)),smul_eq_mul]
  simp only [q,Finset.prod_mul_distrib]
  rfl

end TensorOS.Gram

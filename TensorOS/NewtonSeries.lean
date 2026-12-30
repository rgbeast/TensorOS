module

public import TensorOS.NewtonMajorant

@[expose] public section

/-!
# Joint holomorphic interpolation in any finite number of time gaps

The convergence argument is multivariate. Local uniform convergence of
the finite sums gives complex Fréchet differentiability on the entire
polydisk, and the inverse Cayley map gives the product of half-planes.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Newton
open Finset Metric
variable {ι : Type} [Fintype ι] {C : ℝ} {d : ℕ} {ρ : ι → ℝ} {f : (ι → ℕ) → ℂ}

def polydisk (ι : Type) := {w : ι → ℂ | ∀ i, w i ∈ disk}
def times (ι : Type) := {z : ι → ℂ | ∀ i, z i ∈ right}

lemma times_open (ι : Type) [Fintype ι] : IsOpen (times ι) := by
  rw [times,ofPred_forall]
  exact isOpen_iInter_of_finite fun i => right_open.preimage (continuous_apply i)

def term (f : (ι → ℕ) → ℂ) (m : ι → ℕ) (w : ι → ℂ) :=
  multBasis m w * multCoeff m f

def series (f : (ι → ℕ) → ℂ) (w : ι → ℂ) := ∑' m, term f m w

def extend (f : (ι → ℕ) → ℂ) (z : ι → ℂ) := series f (coord ∘ z)

lemma term_bound (h : Growth f C d) (hr : ∀ i, ρ i < 1)
    {w : ι → ℂ} (hw : ∀ i, decay ‖w i‖ ≤ ρ i) (m : ι → ℕ) :
    ‖term f m w‖ ≤ majorant C d ρ m := by
  rw [term,norm_mul,mul_comm,majorant,multBasis,norm_prod]
  apply (mul_le_mul_of_nonneg_right (h.2 m) (by positivity)).trans
  rw [mul_assoc,← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ h.1
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  rw [mass,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (upper (hr i) (hw i) _) (by positivity)

lemma diff_prod {α : Type} (s : Finset α) {F : α → (ι → ℂ) → ℂ} {w : ι → ℂ}
    (h : ∀ j, DifferentiableAt ℂ (F j) w) :
    DifferentiableAt ℂ (fun z => ∏ j ∈ s, F j z) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [prod_insert hj]
    exact (h j).mul ih

lemma term_diff (m : ι → ℕ) {w : ι → ℂ} (hw : w ∈ polydisk ι) :
    DifferentiableAt ℂ (term f m) w := by
  unfold term multBasis
  refine DifferentiableAt.mul_const (diff_prod _ fun i => ?_) _
  have hh : DifferentiableAt ℂ (fun u : ι → ℂ => u i) w := (differentiable_apply i).differentiableAt
  exact (basis_diff (m i) (mem_ball_zero_iff.mp (hw i)).le).comp w hh

def patch (ρ : ι → ℝ) := {u : ι → ℂ | ∀ i, decay ‖u i‖ < ρ i}

lemma patch_open (ρ : ι → ℝ) : IsOpen (patch ρ) := by
  rw [patch,ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (by unfold decay; fun_prop) continuous_const

omit [Fintype ι] in
lemma patch_subset (ht : ∀ i, ρ i < 1) : patch ρ ⊆ polydisk ι := by
  intro w hw i
  rw [disk,mem_ball_zero_iff]
  have hi := (hw i).trans (ht i)
  unfold decay at hi
  linarith

lemma series_diffAt {w : ι → ℂ} (hm : w ∈ patch ρ) (ht : ∀ i, ρ i < 1)
    {M : (ι → ℕ) → ℝ} (hu : Summable M)
    (hb : ∀ m u, u ∈ patch ρ → ‖term f m u‖ ≤ M m) : DifferentiableAt ℂ (series f) w := by
  have hl := tendstoUniformlyOn_tsum (f := term f) (s := patch ρ) hu hb
  have hd : DifferentiableOn ℂ (series f) (patch ρ) := (NormalFamily.derivative_limit (patch_open ρ)
    (fun s => DifferentiableOn.fun_sum fun j _ u hu =>
      (term_diff j (patch_subset ht hu)).differentiableWithinAt)
      hl.tendstoLocallyUniformlyOn).1
  exact hd.differentiableAt ((patch_open ρ).mem_nhds hm)

theorem Growth.disk_analytic (h : Growth f C d) :
    DifferentiableOn ℂ (series f) (polydisk ι) := by
  intro w hw
  let r (i : ι) := decay (decay ‖w i‖)
  have hp (i : ι) : 0 ≤ r i := by unfold r decay; positivity
  have ht (i : ι) : r i < 1 := by unfold r decay; linarith [mem_ball_zero_iff.mp (hw i)]
  have hm : w ∈ patch r := fun i => by unfold r decay; linarith [mem_ball_zero_iff.mp (hw i)]
  exact (series_diffAt hm ht (majorant_summable h.1 hp ht d)
    (fun m u hu => term_bound h ht (fun i => (hu i).le) m)).differentiableWithinAt

theorem Growth.holomorphic (h : Growth f C d) : DifferentiableOn ℂ (extend f) (times ι) :=
  h.disk_analytic.comp (f := fun z => coord ∘ z)
    (differentiableOn_pi.mpr fun i =>
      coord_diff.comp (differentiable_apply i).differentiableOn fun _ hz => hz i)
    (fun _ hz i => coord_mem (hz i))

theorem series_grid (f : (ι → ℕ) → ℂ) (j : ι → ℕ) : series f (a ∘ j) = f j := by
  rw [series,tsum_eq_sum (s := box j)]
  · exact grid f j
  intro m hm
  rw [term,multBasis_zero (mt mem_box.mpr hm),zero_mul]

theorem extend_grid (f : (ι → ℕ) → ℂ) (j : ι → ℕ) :
    extend f (fun i => sample (j i)) = f j := by
  rw [extend,show coord ∘ (fun i => (sample (j i):ℂ)) = a ∘ j from funext fun i => coord_node _]
  exact series_grid f j

end Newton

end TensorOS

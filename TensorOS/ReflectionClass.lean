module

public import TensorOS.NewtonVectors

@[expose] public section

/-!
# A real-data criterion for joint coefficient bounds

An admissible class is closed under cutting a median active gap and
doubling either side. The arity and the number of active gaps are
distinct variables. No prior complex continuation in several variables
is assumed in the criterion.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Newton

abbrev Ensemble := ∀ (ι : Type), ℕ → ((ι → ℕ) → ℂ) → Prop

variable {I ι : Type} {K : PairKernel I} {E : Ensemble} {A : ℝ} {b n M : ℕ}

/-- Data for one cut. The relabelling is arbitrary, in particular the
coordinates on the reflected half may be in reverse chronological order. -/
structure Cut (K : PairKernel I) (E : Ensemble) (n : ℕ) (f : (ι → ℕ) → ℂ) where
  left : Type
  right : Type
  [fl : Fintype left]
  [fr : Fintype right]
  e : Option (left ⊕ right) ≃ ι
  balanced : Fintype.card left ≤ Fintype.card right + 1 ∧
    Fintype.card right ≤ Fintype.card left + 1
  p : (left → ℕ) → I
  q : (right → ℕ) → I
  u : ℕ
  v : ℕ
  arity : u+v = 2*n
  phase : ℂ
  unit : ‖phase‖ = 1
  real : ∀ j, f (j ∘ e.symm) = phase * cutValues K p q j
  first : E (left ⊕ left) u (diagonal K p)
  second : E (right ⊕ right) v (diagonal K q)

attribute [instance] Cut.fl Cut.fr

structure ClosedUnderCuts (K : PairKernel I) (E : Ensemble) : Prop where
  positive : ∀ {ι : Type} [Fintype ι] {n f}, E ι n f → 0 < n
  split : ∀ {ι : Type} [Fintype ι] {n f}, E ι n f →
    0 < Fintype.card ι → Nonempty (Cut K E n f)

/-- A real sample bound allowing factorial growth in the number of fields. -/
def RealBound (E : Ensemble) (A : ℝ) (b : ℕ) :=
  ∀ {ι : Type} [Fintype ι] {n : ℕ} {f : (ι → ℕ) → ℂ}, E ι n f →
    ∀ j, ‖f j‖ ≤ Real.exp (n * (A+b*Real.log n))

def coefficients (E : Ensemble) (M : ℕ) : Balance.Class := fun n k x =>
  ∃ (ι : Type) (_ : Fintype ι) (f : (ι → ℕ) → ℂ) (m : ι → ℕ),
    E ι n f ∧ k = Fintype.card ι ∧ (∀ i, m i ≤ M) ∧ x = ‖multCoeff m f‖

variable [Fintype ι] {f : (ι → ℕ) → ℂ}

lemma Cut.coeff (h : ReflectionKernel K) (c : Cut K E n f) (m : ι → ℕ) :
    ‖multCoeff m f‖^2 ≤
      4 * ‖multCoeff (duplicate (m ∘ c.e ∘ some ∘ Sum.inl)) (diagonal K c.p)‖ *
      ‖multCoeff (duplicate (m ∘ c.e ∘ some ∘ Sum.inr)) (diagonal K c.q)‖ := by
  rw [multCoeff_equiv c.e]
  have he : multCoeff (m ∘ c.e) (fun j => f (j ∘ c.e.symm)) =
      c.phase * multCoeff (m ∘ c.e) (cutValues K c.p c.q) := by
    rw [multCoeff,multCoeff,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [c.real,mul_left_comm]
  rw [he,norm_mul,c.unit,one_mul]
  exact reflection_cut h c.p c.q _

theorem ClosedUnderCuts.coefficient_split (hc : ClosedUnderCuts K E) (h : ReflectionKernel K)
    (M : ℕ) : Balance.Splits (coefficients E M) where
  nonneg := by rintro _ _ _ ⟨_,_,_,_,_,_,_,rfl⟩; exact norm_nonneg _
  positive := by rintro _ _ _ ⟨_,_,_,_,he,_⟩; exact hc.positive he
  cut := by
    rintro n _ _ ⟨ι,fi,f,m,he,rfl,hm,rfl⟩ hk
    obtain ⟨c⟩ := hc.split he hk
    let l := m ∘ c.e ∘ some ∘ Sum.inl
    let r := m ∘ c.e ∘ some ∘ Sum.inr
    have hl : ∀ i, duplicate l i ≤ M := fun i => by cases i <;> exact hm _
    have hr : ∀ i, duplicate r i ≤ M := fun i => by cases i <;> exact hm _
    refine ⟨c.u,c.v,_,_,_,_,⟨_,_,_,_,c.first,rfl,hl,rfl⟩,
      ⟨_,_,_,_,c.second,rfl,hr,rfl⟩,c.arity,?_,?_,?_,c.coeff h m⟩
    all_goals
      have hcard := Fintype.card_congr c.e
      have hb := c.balanced
      simp only [Fintype.card_option,Fintype.card_sum] at hcard ⊢
      omega

lemma RealBound.crude (hb : RealBound E A b) (M : ℕ) :
    ∀ {n k x}, coefficients E M n k x →
      x ≤ Real.exp (n * (A+b*Real.log n) + k*((M:ℝ)+5)^2) := by
  rintro n _ _ ⟨ι,fi,f,m,he,rfl,hm,rfl⟩
  rw [Real.exp_add]
  exact multCoeff_crude hm (hb he)

theorem ClosedUnderCuts.polynomial (hc : ClosedUnderCuts K E) (h : ReflectionKernel K)
    (hb : RealBound E A b) (he : E ι n f) {m : ι → ℕ} (hm : ∀ i, m i ≤ M) :
    ‖multCoeff m f‖ ≤ Balance.constant A b n (Fintype.card ι) *
      ((M:ℝ)+5)^Balance.degree b n (Fintype.card ι) :=
  Balance.polynomial (hc.coefficient_split h M) (RealBound.crude hb M)
    ⟨ι,inferInstance,f,m,he,rfl,hm,rfl⟩

end Newton

end TensorOS

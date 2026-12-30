module

public import TensorOS.PolynomialLoss

@[expose] public section

/-!
# Bookkeeping for polynomial dependence on external scales
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
structure Scale (X : Type) where
  size : X → ℝ
  one : ∀ x, 1 ≤ size x

namespace Scale
variable {X : Type} {ρ : Scale X} {f g : X → ℝ} {C : ℝ}

def Controls (ρ : Scale X) (f : X → ℝ) :=
  ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ x, 0 ≤ f x ∧ f x ≤ C * ρ.size x ^ N

lemma nonneg (ρ : Scale X) (x) : 0 ≤ ρ.size x := zero_le_one.trans (ρ.one x)

lemma Controls.mono (h : ρ.Controls f) (h₀ : ∀ x, 0 ≤ g x) (he : ∀ x, g x ≤ f x) :
    ρ.Controls g := by
  obtain ⟨C,N,hC,hf⟩ := h
  exact ⟨C,N,hC,fun x => ⟨h₀ x,(he x).trans (hf x).2⟩⟩

lemma size_controls (ρ : Scale X) : ρ.Controls ρ.size :=
  ⟨1,1,one_pos,fun x => ⟨ρ.nonneg x,by simp⟩⟩

lemma fixed (ρ : Scale X) (hC : 0 ≤ C) : ρ.Controls (fun _ => C) :=
  ⟨1+C,0,by positivity,fun _ => ⟨hC,by simp⟩⟩

lemma Controls.add (h : ρ.Controls f) (k : ρ.Controls g) : ρ.Controls (fun x => f x + g x) := by
  obtain ⟨C,N,hC,hf⟩ := h
  obtain ⟨D,M,hD,hg⟩ := k
  refine ⟨C+D,max N M,by positivity,fun x => ⟨add_nonneg (hf x).1 (hg x).1,?_⟩⟩
  rw [add_mul]
  exact add_le_add ((hf x).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (ρ.one x) (le_max_left _ _)) hC.le))
    ((hg x).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (ρ.one x) (le_max_right _ _)) hD.le))

lemma Controls.mul (h : ρ.Controls f) (k : ρ.Controls g) : ρ.Controls (fun x => f x * g x) := by
  obtain ⟨C,N,hC,hf⟩ := h
  obtain ⟨D,M,hD,hg⟩ := k
  refine ⟨C*D,N+M,by positivity,fun x => ⟨mul_nonneg (hf x).1 (hg x).1,?_⟩⟩
  rw [pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hf x).2 (hg x).2 (hg x).1 (mul_nonneg hC.le (pow_nonneg (ρ.nonneg x) _))

lemma Controls.pow (h : ρ.Controls f) (m : ℕ) : ρ.Controls (fun x => f x ^ m) := by
  obtain ⟨C,N,hC,hf⟩ := h
  refine ⟨C^m,N*m,by positivity,fun x => ⟨pow_nonneg (hf x).1 _,?_⟩⟩
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (hf x).1 (hf x).2 _

lemma Controls.scale (h : ρ.Controls f) (hC : 0 ≤ C) : ρ.Controls (fun x => C * f x) :=
  (ρ.fixed hC).mul h

lemma Controls.plus (h : ρ.Controls f) (hC : 0 ≤ C) : ρ.Controls (fun x => f x + C) :=
  h.add (ρ.fixed hC)

lemma Controls.left (h : ρ.Controls f) (hC : 0 ≤ C) : ρ.Controls (fun x => C + f x) :=
  (ρ.fixed hC).add h

end Scale

end TensorOS

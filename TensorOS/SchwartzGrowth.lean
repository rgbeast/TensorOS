module

public import TensorOS.RayEstimate
public import TensorOS.SpectralExtension

@[expose] public section

/-!
# A single Schwartz order and constant valid across all arities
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
open MeasureTheory JointVacuum Forward
open TimeSections (up)
open Chronos
namespace Rates
variable {n w N q k : ℕ} {D s : ℝ}
variable {G : FunctionAt n} {a : Events n → ℂ} {T : Functional n}

def cost (D : ℝ) (w : ℕ) := 3^w * (D * (4:ℝ)^w * π^4)

lemma pi_one : (1:ℝ) ≤ π^4 := one_le_pow₀ (by linarith [Real.pi_gt_three])

lemma cost_one (hD : 1 ≤ D) (w : ℕ) : 1 ≤ cost D w :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by norm_num))) pi_one)

lemma expenses (hn : 0 < n) (hd : 1 ≤ D) (hw : N+8*n ≤ n*w) (f : Test n) :
    3^(N+1) * (price D w f * (π^4)^n) ≤ cost D w ^ (n^2) * aritySeminorm n w f := by
  have h0 : n ≤ n^2 := by nlinarith
  have h₁ : (3:ℝ)^(N+1) ≤ (3^w)^(n^2) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (show N+1 ≤ w*n^2 by nlinarith)
  have h₂ : (2:ℝ)^(n*w) * (2^n:ℝ)^(n*w) ≤ (4^w)^(n^2) := by
    calc
      _ ≤ (2^n:ℝ)^(n*w) * (2^n:ℝ)^(n*w) := by
        gcongr
        exact le_self_pow₀ (by norm_num) hn.ne'
      _ = _ := by
        rw [← mul_pow,← mul_pow,show (2:ℝ)*2 = 4 by norm_num,← pow_mul,← pow_mul,
          show n*(n*w) = w*n^2 by ring]
  have h₃ : (π^4)^n ≤ (π^4)^(n^2) := pow_le_pow_right₀ pi_one h0
  rw [cost,mul_pow (3^w),mul_pow (D*4^w),mul_pow D]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ D^(n^2)))
      h₃ (by positivity) (by positivity)) (by positivity) (by positivity))
    (by positivity : 0 ≤ aritySeminorm n w f))
  unfold price
  exact le_of_eq (by ring)

theorem uniform_boundary (h : RayRate G D (q*n)) (hd : 1 ≤ D)
    (ha : Continues a G) (ht : TimeTrace G T) (hn : 0 < n) (f : Test n) :
    ‖T (transport n f)‖ ≤ cost D (q+8) ^ (n^2) * aritySeminorm n (q+8) f := by
  have hw : q*n+8*n ≤ n*(q+8) := by nlinarith
  exact (temporal_boundary h (zero_le_one.trans hd) ha ht hw hn f).trans
    (expenses hn hd hw f)

end Rates

open ComponentData (Kernels)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {G : Chronos.Family r} {B : Kernels r}

/-- OS-II Wightman growth in the time-first chart, in the square of
Schwartz seminorms through weight and derivative orders n*w. -/
def WightmanGrowth (B : Kernels r) : Prop :=
  ∀ (T : Set Tag), T.Finite → ∃ (D : ℝ) (w : ℕ), 1 ≤ D ∧ 0 < w ∧
    ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → Index r, (∀ j, i j ∈ components r T) →
      ∀ f : Test n, ‖B i (transport n f)‖ ≤ D^(n^2) * aritySeminorm n w f

theorem TimeBoundary.growth (h : TimeBoundary A G B)
    (hg : ∀ (T : Set Tag), T.Finite → UniformRate r T G) : WightmanGrowth B := by
  intro T ht
  obtain ⟨D,q,hd,_,hb⟩ := hg T ht
  have he : 1 ≤ D*12^q := one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ (by norm_num))
  refine ⟨Rates.cost (D*12^q) (q+8),q+8,Rates.cost_one he _,by omega,?_⟩
  intro n hn i hi f
  exact Rates.uniform_boundary (Rates.ray_rate hn hd (hb hn i hi)) he (h i).1 (h i).2 hn f

end TensorOS

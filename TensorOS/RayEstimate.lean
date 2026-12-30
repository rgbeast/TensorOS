module

public import TensorOS.RayTests
public import TensorOS.BoundaryRate

@[expose] public section

/-!
# A quantitative estimate of the temporal boundary on Schwartz tests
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

/-- The integration cost is independent of the height parameter. -/
def price (D : ℝ) (w : ℕ) (f : Test n) :=
  D^(n^2) * (2^(n*w) * aritySeminorm n w f * (2^n:ℝ)^(n*w))

lemma price_nonneg (hd : 0 ≤ D) (w : ℕ) (f : Test n) : 0 ≤ price D w f := by
  unfold price; positivity

lemma majorize (h : RayRate G D N) (hd : 0 ≤ D) (hk : k ≤ n*w) (hw : N+8*n ≤ n*w)
    (f : Test n) (hs : 0 < s) (hu : s ≤ 1) (x : Events n) :
    ‖wave G (point x (s • axis n)) * ((along (axis n))^[k] f) x‖ ≤
      (price D w f / s^N) * weightL1 x := by
  apply weightL1_bound
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h s hs hu x) (norm_nonneg _)) (by positivity)).trans
  have hb := test_bound hk hw f x
  rw [pow_add] at hb
  unfold price
  apply (le_of_eq ?_).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (pow_nonneg hd _)) (by positivity : 0 ≤ s^N))
  ring

lemma smeared (h : RayRate G D N) (hd : 0 ≤ D) (hk : k ≤ n*w) (hw : N+8*n ≤ n*w)
    (f : Test n) (hs : 0 < s) (hu : s ≤ 1) :
    ‖evaluate (wave G) (axis n) ((along (axis n))^[k] f) s‖ ≤
      price D w f * (π^4)^n / s^N := by
  rw [evaluate]
  apply (norm_integral_le_of_norm_le ((weightL1_integrable n).const_mul (price D w f / s^N))
    (ae_of_all _ (majorize h hd hk hw f hs hu))).trans_eq
  rw [integral_const_mul,weightL1_integral]
  ring

theorem temporal_boundary (h : RayRate G D N) (hd : 0 ≤ D)
    (ha : Continues a G) (ht : TimeTrace G T) (hw : N+8*n ≤ n*w) (hn : 0 < n) (f : Test n) :
    ‖T (transport n f)‖ ≤ 3^(N+1) * (price D w f * (π^4)^n) := by
  let F := fun _ : Unit => evaluate (wave G) (axis n)
  have he : BoundaryPowers.Equation F (along (axis n)) :=
    fun _ g _ hs => (ha.ray (standard_strict n)).derivative g hs
  refine limit_bound (f := f) he
    (mul_nonneg (price_nonneg hd _ _) (by positivity)) ?_ () (ht _ (standard_strict n) f)
  intro k hk _ t ht hu
  exact smeared h hd (by omega) hw f ht hu

end Rates

end TensorOS

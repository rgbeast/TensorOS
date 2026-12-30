module

public import TensorOS.ScaleStrip

@[expose] public section

/-!
# The rescaled Euclidean equation on the imaginary parameter axis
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
open MeasureTheory JointVacuum
open Boost
open Complex (I)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {G : Chronos.Family r}
  {B : ComponentData.Kernels r} {f : Test n} {u : Times n} {d : Axis}
namespace Ward
variable {q : ℝ} {a : Events n → ℂ} {g : Chronos.FunctionAt n}

lemma time_order (hz : (q:ℂ)*I ∈ safe u (tsupport ⇑f)) (hq : q ≠ 0)
    (x : Events n) (hx : x ∈ tsupport ⇑f) :
    scale hq n x + lift n u ∈ chronological n := by
  have hs := hz x hx
  rw [imag_stamp,Chronos.real_tube] at hs
  change StrictMono (times n (scale hq n x + lift n u))
  rw [scaled_time]
  exact hs

lemma real_probe (h : Chronos.Continues a g) (hz : (q:ℂ)*I ∈ safe u (tsupport ⇑f))
    (hq : q ≠ 0) (x : Events n) (hx : x ∈ tsupport ⇑f) :
    g x (stamp u (q*I) x) = a (scale hq n x + lift n u) := by
  have hs := hz x hx
  rw [imag_stamp,Chronos.real_tube] at hs
  rw [imag_stamp,h.trace _ _ hs,scaled_config]

lemma probe_at (h : Chronos.Continues a g) (hz : (q:ℂ)*I ∈ safe u (tsupport ⇑f))
    (hq : q ≠ 0) :
    probe g u f (q*I) = ∫ x, a (scale hq n x + lift n u) * f x := by
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f x = 0
  · simp [hx]
  rw [real_probe h hz hq _ (subset_tsupport _ hx)]

lemma derivative_at (d : Axis) (f : Test n)
    (hq : q ≠ 0) (u : Times n) (x : Events n) (b : ℂ) :
    b * Flow.rate (vertical d n) f x - (q:ℂ)^2 * (b * Flow.rate (horizontal d n) f x) -
      q * (b * shift (drift d n u) f x) =
    q * (b * fderiv ℝ f x ((scale hq n).symm (spin d n (scale hq n x + lift n u)))) := by
  have he := congrArg (fderiv ℝ f x) (conjugate hq x d u)
  simp only [map_sub,_root_.map_smul,Complex.real_smul,Complex.ofReal_pow] at he
  rw [Flow.rate_apply,Flow.rate_apply,shift_apply,mul_left_comm (q:ℂ) b
    (fderiv ℝ f x ((scale hq n).symm _)),he]
  ring

lemma evaluated (h : Chronos.Continues a g) (hc : HasCompactSupport ⇑f)
    (hz : (q:ℂ)*I ∈ safe u (tsupport ⇑f)) (hq : q ≠ 0) (d : Axis) :
    probe g u (Flow.rate (vertical d n) f) (q*I) -
        (q:ℂ)^2 * probe g u (Flow.rate (horizontal d n) f) (q*I) -
        q * probe g u (shift (drift d n u) f) (q*I) =
      q * ∫ x, a (scale hq n x + lift n u) *
        fderiv ℝ f x ((scale hq n).symm (spin d n (scale hq n x + lift n u))) := by
  have hi (b : Test n) (hs : tsupport ⇑b ⊆ tsupport ⇑f) :=
    integrable h (f := b) (IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hs) hs hz
  have hv := hi _ (Flow.rate_support (vertical d n) f)
  have hh := (hi _ (Flow.rate_support (horizontal d n) f)).const_mul ((q:ℂ)^2)
  have hs := (hi _ (shift_support (drift d n u) f)).const_mul (q:ℂ)
  simp only [probe,← integral_const_mul]
  rw [← integral_sub hv hh,← integral_sub (hv.sub' hh) hs]
  apply integral_congr_ae
  filter_upwards with x
  rw [derivative_at d f hq u x]
  by_cases hx : x ∈ tsupport ⇑f
  · rw [real_probe h hz hq x hx]
  have he : fderiv ℝ f x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (fun h' => tsupport_fderiv_subset ℝ h') hx)
  simp [he]

theorem rescaled (e : E1 S) (ha : OrderedDensity S A)
    (hg : ∀ {m : ℕ} (i : Fin m → Index r), Chronos.Continues (A i) (G i))
    (i : Fin n → Index r) (d : Axis) (hc : HasCompactSupport ⇑f)
    (hz : (q:ℂ)*I ∈ safe u (tsupport ⇑f)) (hq : q ≠ 0) :
    probe (G i) u (Flow.rate (vertical d n) f) (q*I) -
      (q:ℂ)^2 * probe (G i) u (Flow.rate (horizontal d n) f) (q*I) -
      q * probe (G i) u (shift (drift d n u) f) (q*I) =
      q * ∑ j : Indices i, coefficient d i j * probe (G (reindex i j)) u f (q*I) := by
  rw [evaluated (hg i) hc hz hq,transport _ _ e ha i d hc (time_order hz hq)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (probe_at (hg _) hz hq).symm

end Ward

end TensorOS

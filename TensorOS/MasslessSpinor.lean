module

public import TensorOS.PointStates
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

/-!
# An integral for the massless scalar covariance in four dimensions

The two copies of the real plane parametrize a complex spinor.
A quadratic function of the spinor gives a null momentum. We need
only its Gaussian integral, with the normalization fixed below.
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.Gaussian

open MeasureTheory
open Complex (I)
open scoped InnerProductSpace

def radiusSq (x : Point) := ∑ j, (x j)^2
def covariance (x y : Point) := (radiusSq (y-x))⁻¹

lemma radius_coord (x : Point) (j : Fin 4) : (x j)^2 ≤ radiusSq x :=
  Finset.single_le_sum (f := fun k => (x k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

lemma radius_pos {x : Point} (h : 0 < x 0) : 0 < radiusSq x :=
  (sq_pos_of_pos h).trans_le (radius_coord x 0)

namespace Spinor

abbrev Pair := Fin 2 → ℝ
def size (u : Pair) := ∑ j, (u j : ℂ)^2

def plus (x : Point) := (x 0 : ℂ) + (x 1 : ℂ)*I
def minus (x : Point) := (x 0 : ℂ) - (x 1 : ℂ)*I

def c (x : Point) (u : Pair) : Fin 2 → ℂ :=
  ![2*I*((x 2 : ℂ)*u 0 - (x 3 : ℂ)*u 1),2*I*((x 2 : ℂ)*u 1 + (x 3 : ℂ)*u 0)]

def quadraticExp (b : ℂ) (d : Fin 2 → ℂ) (v : Pair) :=
  Complex.exp (-b*size v + ∑ i, d i * v i)

def wave (x : Point) (u v : Pair) :=
  Complex.exp (-minus x * size u) * quadraticExp (plus x) (c x u) v

lemma plus_pos (x : Point) (h : 0 < x 0) : 0 < (plus x).re := by simpa [plus] using h

lemma split (x : Point) (u : Pair) :
    ∑ j, (c x u j)^2 = -4 * ((x 2 : ℂ)^2 + (x 3 : ℂ)^2) * size u := by
  simp only [c,size,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    mul_pow,Complex.I_sq]
  ring

lemma determinant (x : Point) :
    minus x * plus x + ((x 2 : ℂ)^2 + (x 3 : ℂ)^2) = (radiusSq x : ℂ) := by
  rw [minus,plus,mul_comm (_-_),← sq_sub_sq,mul_pow,Complex.I_sq]
  simp only [radiusSq,Fin.sum_univ_four,Complex.ofReal_add,Complex.ofReal_pow]
  ring

lemma wave_pair (x y : Point) (u v : Pair) :
    conj (wave x u v) * wave y u v = wave (y-reflect x) u v := by
  unfold wave quadraticExp
  simp only [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  have he (j : Fin 4) : reflect x j = if j = 0 then -x j else x j := rfl
  simp [he,minus,plus,c,size,Fin.sum_univ_two,map_ofNat]
  ring

lemma integrable_inner (x : Point) (h : 0 < x 0) (u : Pair) :
    Integrable (wave x u) :=
  (GaussianFourier.integrable_cexp_neg_mul_sum_add (plus_pos x h) (c x u)).const_mul _

lemma integral_exp {b : ℂ} (hb : 0 < b.re) (d : Fin 2 → ℂ) :
    ∫ v : Pair, quadraticExp b d v =
      (π / b) * Complex.exp ((∑ j, d j ^ 2) / (4 * b)) := by
  simpa only [quadraticExp,size,Fintype.card_fin,Nat.cast_ofNat,div_self (by norm_num : (2:ℂ) ≠ 0),
    Complex.cpow_one] using GaussianFourier.integral_cexp_neg_mul_sum_add hb d

def center (x : Point) := (radiusSq x : ℂ) / plus x

lemma center_pos (x : Point) (h : 0 < x 0) : 0 < (center x).re := by
  have hb := plus_pos x h
  have hn : plus x ≠ 0 := fun e => by simp [e] at hb
  have hd : 0 < Complex.normSq (plus x) := Complex.normSq_pos.mpr hn
  rw [center,Complex.div_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero]
  exact div_pos (mul_pos (radius_pos h) hb) hd

theorem integrate_inner (x : Point) (h : 0 < x 0) (u : Pair) :
    (∫ v : Pair, wave x u v) = (π / plus x) * quadraticExp (center x) 0 u := by
  have hp := plus_pos x h
  have hn : plus x ≠ 0 := fun e => by simp [e] at hp
  unfold wave
  rw [integral_const_mul,integral_exp hp,mul_left_comm,← Complex.exp_add,split]
  simp only [quadraticExp,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  congr 2
  rw [center,← determinant x]
  field_simp
  ring

theorem integrable_outer (x : Point) (h : 0 < x 0) :
    Integrable (fun u : Pair => ∫ v, wave x u v) := by
  simp_rw [integrate_inner x h]
  exact (GaussianFourier.integrable_cexp_neg_mul_sum_add (center_pos x h) 0).const_mul _

theorem evaluate (x : Point) (h : 0 < x 0) :
    (∫ u : Pair, ∫ v : Pair, wave x u v) = ((π^2 * (radiusSq x)⁻¹ : ℝ) : ℂ) := by
  have hp := plus_pos x h
  have hn : plus x ≠ 0 := fun e => by simp [e] at hp
  have hq : (radiusSq x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (radius_pos h).ne'
  simp_rw [integrate_inner x h]
  rw [integral_const_mul,integral_exp (center_pos x h)]
  simp only [Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero,zero_div,Complex.exp_zero,mul_one,center,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv]
  field_simp

end Spinor

end TensorOS.Gaussian

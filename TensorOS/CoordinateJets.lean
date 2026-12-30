module

public import TensorOS.LinearOrders

@[expose] public section

/-!
# Coordinate jets and operator norms

We use the coordinate convention of OS II (2.1), also used by the
OSReconstruction comparator. The estimates below work for any finite
number of coordinates, including the empty configuration.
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
namespace Coordinates

variable {m b r : ℕ}

def weight (x : Fin m → ℝ) : ℝ := Real.sqrt (1 + ∑ i, (x i)^2)

lemma weight_one (x : Fin m → ℝ) : 1 ≤ weight x := by
  exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by
    rw [one_pow]; exact le_add_of_nonneg_right (by positivity))

lemma weight_lower (x : Fin m → ℝ) : ‖x‖ ≤ weight x := by
  have hh := zero_le_one.trans (weight_one x)
  apply (pi_norm_le_iff_of_nonneg hh).mpr
  intro i
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  rw [Real.norm_eq_abs, sq_abs]
  exact (Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

lemma weight_upper (x : Fin m → ℝ) : weight x ≤ (m+1 : ℝ) * max 1 ‖x‖ := by
  have h := le_max_left (1:ℝ) ‖x‖
  have hu : ∑ i, (x i)^2 ≤ m * (max 1 ‖x‖)^2 := by
    have hg (i : Fin m) : (x i)^2 ≤ (max 1 ‖x‖)^2 := by
      rw [← sq_abs,← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x i).trans (le_max_right ..)) _
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hg i)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow]
  calc
    _ ≤ (m+1 : ℝ) * (max 1 ‖x‖)^2 := by nlinarith [one_le_pow₀ (n := 2) h]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      (sq_nonneg _)

abbrev Jet (m b : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin b => Fin m → ℝ) ℂ

def axes (c : Fin b → Fin m) : Fin b → Fin m → ℝ := fun k => Pi.single (c k) 1

lemma axis_le (J : Jet m b) (c : Fin b → Fin m) : ‖J (axes c)‖ ≤ ‖J‖ := by
  apply (J.le_opNorm _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    simp [axes, Pi.single_apply]
    split <;> simp

/-- Pay for expanding the multilinear form into at most m^b coordinates. -/
lemma from_axes (J : Jet m b) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ c : Fin b → Fin m, ‖J (axes c)‖ ≤ C) : ‖J‖ ≤ m^b * C := by
  apply J.opNorm_le_bound (by positivity)
  intro y
  let part := fun i j => y i j • (Pi.single j 1 : Fin m → ℝ)
  have hs : (fun i => ∑ j, part i j) = y := by
    ext i k
    simp [part, Finset.sum_apply, Pi.single_apply]
  calc
    _ = ‖∑ c : Fin b → Fin m, J (fun i => part i (c i))‖ := by rw [← J.map_sum part,hs]
    _ ≤ ∑ _ : Fin b → Fin m, C * ∏ i, ‖y i‖ := by
      apply (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro c _
      rw [show (fun i => part i (c i)) = (fun i => y i (c i) • axes c i) from rfl,
        J.map_smul_univ,norm_smul,norm_prod,mul_comm]
      exact mul_le_mul (h c) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => norm_le_pi_norm _ _)) (by positivity) hc
    _ = _ := by simp [mul_assoc]

def value (r : ℕ) (f : SchwartzMap (Fin m → ℝ) ℂ)
    (x : Fin m → ℝ) (b : ℕ) (c : Fin b → Fin m) : ℝ :=
  weight x ^ r * ‖iteratedFDeriv ℝ b f x (axes c)‖

def values (r : ℕ) (f : SchwartzMap (Fin m → ℝ) ℂ) : Set ℝ :=
  {v | ∃ (x : Fin m → ℝ) (b : ℕ), b ≤ r ∧ ∃ c : Fin b → Fin m, v = value r f x b c}

def size (r : ℕ) (f : SchwartzMap (Fin m → ℝ) ℂ) : ℝ := sSup (values r f)

end Coordinates

end TensorOS

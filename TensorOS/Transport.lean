module

public import TensorOS.Wick

@[expose] public section

/-!
# Simultaneous transport of points and components

Euclidean covariance is tested only when the original and transformed
times are both in increasing order. No symmetry across a coincidence
or growth near the wall of a chamber is required here.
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
open Wightman.Multiplet (multiplier)
open Complex (I)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}

def move (U : Mat) (v : Point) (x : Events n) : Events n := fun k => U *ᵥ x k + v

def EuclideanCovariant (S : Schwinger r) : Prop :=
  ∀ {n : ℕ} (U : Mat), Rotation U → ∀ (v : Point) (i : Fin n → Index r)
    (x : Events n), x ∈ chronological n → move U v x ∈ chronological n →
      (∑ b : Indices i, tensorEntry (liftMat U) i b *
        S (reindex i b) (move U v x)) = S i x

namespace Orbit
variable (p : Orbit)

def action (z : ℂ) (w : ComplexPoints n) : ComplexPoints n :=
  fun k i => (∑ j, p.linear z i j * w k j) + p.displacement z i

lemma action_real (s : ℝ) (w : ComplexPoints n) :
    p.action s w = Forward.frameMap (p.frame s) w := by
  funext k i
  simp only [action, Forward.frameMap, p.linear_real, p.displacement_real, liftMat_apply]

lemma action_imag (s : ℝ) (x : Events n) :
    p.action (s * I) (wick x) = wick (move (p.rotation s) (p.translation s) x) := by
  funext k i
  simp only [action, wick, move, Pi.add_apply, mulVec, dotProduct,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, mul_add, Finset.mul_sum,
    ← mul_assoc, p.linear_imag, p.displacement_imag]

lemma diff_action (w : ComplexPoints n) : Differentiable ℂ (fun z => p.action z w) := by
  refine differentiable_pi.mpr fun k => differentiable_pi.mpr fun i => ?_
  exact (Differentiable.fun_sum (fun j _ => (p.entire i j).mul (differentiable_const (w k j)))).add
    (show Differentiable ℂ (fun z => p.displacement z i) by
      unfold displacement
      by_cases hi : i = 0 <;> simp only [hi, ite_true, ite_false] <;> fun_prop)

lemma diff_entry (i : Fin n → Index r) (b : Indices i) :
    Differentiable ℂ (fun z => tensorEntry (p.linear z) i b) :=
  Differentiable.fun_finsetProd fun k _ =>
    Differentiable.fun_finsetProd fun l _ => p.entire (b k l) ((i k).2 l)

def pull (F : AnalyticData.Family r) (i : Fin n → Index r) (w : ComplexPoints n) (z : ℂ) :=
  ∑ b : Indices i, tensorEntry (p.linear z) i b * F (reindex i b) (p.action z w)

lemma pull_real (F : AnalyticData.Family r) (i : Fin n → Index r) (w : ComplexPoints n)
    (s : ℝ) :
    p.pull F i w s =
      Forward.frameSum (p.frame s) (fun b => ∏ k,
        TensorLabels.coefficient (i k) (b k) (p.frame s).lin)
        (fun b : Indices i => F (reindex i b)) w := by
  simp only [pull, Forward.frameSum, p.action_real, p.linear_real, tensorEntry_frame]

lemma pull_imag (F : AnalyticData.Family r) (i : Fin n → Index r) (x : Events n) (s : ℝ) :
    factors i * p.pull F i (wick x) (s * I) =
      ∑ b : Indices i, tensorEntry (liftMat (p.rotation s)) i b *
        euclideanTrace F (reindex i b) (move (p.rotation s) (p.translation s) x) := by
  simp only [pull, euclideanTrace, Finset.mul_sum, ← mul_assoc, entry_imag, action_imag]

def region (w : ComplexPoints n) :=
  {z : ℂ | p.action z w ∈ domain (afterFirst n)}

lemma region_open (w : ComplexPoints n) : IsOpen (p.region w) :=
  (Forward.domain_open _).preimage (p.diff_action w).continuous

lemma real_inside {w : ComplexPoints n} (hw : w ∈ domain (afterFirst n)) (s : ℝ) :
    (s : ℂ) ∈ p.region w := by
  change p.action s w ∈ domain (afterFirst n)
  rw [p.action_real]
  exact Forward.frame_domain _ hw

lemma pull_diff {F : AnalyticData.Family r} (hf : Holomorphic F)
    (i : Fin n → Index r) (w : ComplexPoints n) :
    DifferentiableOn ℂ (p.pull F i w) (p.region w) := by
  unfold pull
  refine DifferentiableOn.fun_sum fun b _ => (p.diff_entry i b).differentiableOn.mul ?_
  exact (hf _).comp (p.diff_action w).differentiableOn fun _ h => h

end Orbit

end TensorOS

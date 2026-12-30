module

public import TensorOS.RotationFlow

@[expose] public section

/-!
# Differentiating Euclidean covariance inside the flat-test domain

A continuous extension of each distribution is used as a device for
differentiating a curve of Schwartz tests. Every value actually used
comes from a test supported away from all coincidence diagonals.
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

def entry (d : Axis) (i : Fin n → Index r) (j : Indices i) (s : ℝ) :=
  tensorEntry (liftMat (tilt d s)) i j

def coefficient (d : Axis) (i : Fin n → Index r) (j : Indices i) := deriv (entry d i j) 0

lemma tilt_diff (d : Axis) (k l : Fin 4) :
    Differentiable ℝ (fun s => liftMat (tilt d s) k l) := by
  simp only [liftMat_apply,tilt_value,Pol.turn,Pol.changePlane,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  fun_prop

lemma entry_diff (d : Axis) (i : Fin n → Index r) (j : Indices i) :
    Differentiable ℝ (entry d i j) := by
  unfold entry tensorEntry
  exact Differentiable.fun_finsetProd fun k _ =>
    Differentiable.fun_finsetProd fun l _ => tilt_diff d (j k l) ((i k).2 l)

lemma rotated_flat (hs : ∀ x ∈ tsupport ⇑f, Injective x) (d : Axis) (s : ℝ) :
    Flat (changeVariables (rotate d n s) f) := by
  apply flat_off
  intro x hx i j hij
  have he : rotate d n s x ∈ tsupport ⇑f :=
    tsupport_comp_subset_preimage f (rotate d n s).continuous hx
  exact hs _ he (by rw [rotate_at,rotate_at,hij])

lemma rotate_identity (e : E1 S) (i : Fin n → Index r) (d : Axis)
    (hs : ∀ x ∈ tsupport ⇑f, Injective x) (s : ℝ) :
    Local.extension (S i) (changeVariables (rotate d n s) f) =
      ∑ j : Indices i, entry d i j s * Local.extension (S (reindex i j)) f := by
  let a : ZeroTest n := ⟨f,flat_off hs⟩
  let b : ZeroTest n := ⟨_,rotated_flat hs d s⟩
  rw [show Local.extension (S i) _ = S i b from Local.extension_apply _ b,
    ← e.rotation i _ (tilt_proper d s) a b (fun _ => rfl)]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (entry d i j s * ·) (Local.extension_apply _ a).symm

theorem euclidean (e : E1 S) (i : Fin n → Index r) (d : Axis)
    (hs : ∀ x ∈ tsupport ⇑f, Injective x) :
    Local.extension (S i) (Flow.rate (spin d n) f) =
      ∑ j : Indices i, coefficient d i j * Local.extension (S (reindex i j)) f := by
  have ht := Flow.pull (Local.extension (S i)) (spin d n) (rotate d n)
    (inverse_cont d) (rotate_deriv d) f 0
  have hf : changeVariables (rotate d n 0) f = f :=
    SchwartzMap.ext fun x => congrArg f (rotate_zero d x)
  rw [hf,funext (rotate_identity e i d hs)] at ht
  exact ht.unique (HasDerivAt.fun_sum (fun j _ =>
    ((entry_diff d i j 0).hasDerivAt).mul_const (Local.extension (S (reindex i j)) f)))

lemma euclidean_integral (e : E1 S) (ha : OrderedDensity S A) (i : Fin n → Index r)
    (d : Axis) (hc : HasCompactSupport ⇑f) (ho : tsupport ⇑f ⊆ chronological n) :
    (∫ x, A i x * Flow.rate (spin d n) f x) =
      ∑ j : Indices i, coefficient d i j * ∫ x, A (reindex i j) x * f x := by
  have hr : ∀ (i : Fin n → Index r) (g : Test n), HasCompactSupport ⇑g →
      tsupport ⇑g ⊆ chronological n →
      Local.extension (S i) g = ∫ x, A i x * g x := by
    intro j g hgc hgo
    let b : ZeroTest n := ⟨g, flat_off fun _ hx => chronological_injective (hgo hx)⟩
    exact (Local.extension_apply _ b).trans (ha.pairing j b hgc hgo)
  have ht := Flow.rate_support (spin d n) f
  rw [← hr i _ (IsCompact.of_isClosed_subset hc (isClosed_tsupport _) ht) (ht.trans ho),
    euclidean e i d (fun _ hx => chronological_injective (ho hx))]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (hr _ _ hc ho)

end Ward

end TensorOS

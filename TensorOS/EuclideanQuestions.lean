module

public import TensorOS.GappedReconstruction
public import TensorOS.EvaluationTopology

@[expose] public section

/-!
# Individual finite tests for the basic Euclidean axioms

Every admissibility witness in this indexing type is independent of S.
Positivity probes use coefficients with rational real and imaginary parts.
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
open Reconstruction (checkProbe matrix_countable Nonnegative nonnegative_closed finiteValue)
open scoped Classical
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r}
namespace Reduction

inductive Question (r : Tag → ℕ) where
  | normalize (i : Fin 0 → Index r) (f : ZeroTest 0)
  | translate {n : ℕ} (i : Fin n → Index r) (v : Point) (f g : ZeroTest n)
      (he : ∀ x, g.val x = f.val (fun k => x k + v))
  | rotate {n : ℕ} (i : Fin n → Index r) (U : Mat) (hu : Rotation U)
      (f g : ZeroTest n) (he : ∀ x, g.val x = f.val (fun k => U *ᵥ x k))
  | symmetric {n : ℕ} (i : Fin n → Index r) (σ : Equiv.Perm (Fin n))
      (f g : ZeroTest n) (he : ∀ y, g.val y = f.val (y ∘ σ.symm))
  | positive (c : Reconstruction.Probe (Packet r))

def pass (S : Distributions r) : Question r → Prop
  | .normalize i f => S i f = f.val 0
  | .translate i _ f g _ => S i f = S i g
  | .rotate i U _ f g _ =>
      (∑ b : Indices i, tensorEntry (liftMat U) i b * S (reindex i b) f) = S i g
  | .symmetric i σ f g _ => S (i ∘ σ) g = S i f
  | .positive c => checkProbe (reflectedForm S) c

theorem pass_iff : (∀ c, pass S c) ↔ Basic S := by
  constructor
  · intro h
    refine ⟨fun i f => h (.normalize i f),
      ⟨fun i v f g he => h (.translate i v f g he),
        fun i U hu f g he => h (.rotate i U hu f g he)⟩,
      (matrix_countable _).mpr (fun c => h (.positive c)),
      fun i σ f g he => h (.symmetric i σ f g he)⟩
  · intro h c
    cases c with
    | normalize i f => exact h.normalized i f
    | translate i v f g he => exact h.invariance.translation i v f g he
    | rotate i U hu f g he => exact h.invariance.rotation i U hu f g he
    | symmetric i σ f g he => exact h.symmetry i σ f g he
    | positive c => exact (matrix_countable _).mp h.positive c

lemma closed_pass (c : Question r) : IsClosed {x : Hierarchy r | pass x.S c} := by
  cases c with
  | normalize i f => exact isClosed_eq (continuous_eval i f) continuous_const
  | translate i _ f g _ => exact isClosed_eq (continuous_eval i f) (continuous_eval i g)
  | symmetric i σ f g _ => exact isClosed_eq (continuous_eval (i ∘ σ) g) (continuous_eval i f)
  | rotate i U _ f g _ =>
    apply isClosed_eq _ (continuous_eval i g)
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (continuous_eval _ _)
  | positive c =>
    apply nonnegative_closed.preimage
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (continuous_const.mul (continuous_eval _ _))

end Reduction

end TensorOS

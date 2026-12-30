module

public import TensorOS.QualitativeTimes
public import TensorOS.TimeIdentity

@[expose] public section

/-!
# Qualitative time continuation from the normalized axioms E0 through E2

The open domain in this theorem is defined by strict inequalities on the
real parts of the Euclidean times. No arity bound, permutation symmetry
or cluster assumption is used. No claim on the boundary rate is implicit.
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
open Sites
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}

namespace Chronos

structure Trace (a : Events n → ℂ) (G : FunctionAt n) : Prop where
  holomorphic : ∀ x, DifferentiableOn ℂ (G x) (tube n)
  continuous : ∀ x z, z ∈ tube n → ContinuousAt (Function.uncurry G) (x,z)
  trace : ∀ x t, StrictMono t → G x (Newton.asComplex t) = a (config x t)
  spatial_eq : ∀ {x y}, (∀ j, spatial (x j) = spatial (y j)) → G x = G y

variable {a : Events n → ℂ} {G H : FunctionAt n}

theorem Trace.unique (h : Trace a G) (k : Trace a H) (x : Events n) :
    EqOn (G x) (H x) (tube n) :=
  identity (h.holomorphic x) (k.holomorphic x) fun t ht =>
    (h.trace x t ht).trans (k.trace x t ht).symm

theorem continues_iff : Continues a G ↔ Trace a G ∧ Growth G :=
  ⟨fun h => ⟨⟨h.holomorphic,h.continuous,h.trace,h.spatial_eq⟩,h.bound⟩,
    fun ⟨h,b⟩ => ⟨h.holomorphic,h.continuous,h.trace,b,h.spatial_eq⟩⟩

theorem qualitative (h : OrderedDensity S A) (et : E1a S) (e : E2 S)
    (i : Fin n → Index r) : Trace (A i) (extension A i) := by
  cases n with
  | zero => exact (continues_iff.mp (empty A i)).1
  | succ n =>
    have b := branches h et e (Nat.succ_pos n) i (Gaps.all n)
    exact ⟨fun x _ hz => (combined_diff h et b x hz).differentiableWithinAt,
      fun x _ hz => combined_cont h et b x hz,
      fun x _ ht => combined_real h et b x ht,
      fun hx => combined_spatial hx⟩

end Chronos

theorem E2.temporal (e : E2 S) (unit : Normalized S) (et : E1 S) :
    OrderedDensity S (recovered S) ∧
      ∀ {n : ℕ} (i : Fin n → Index r),
        Chronos.Trace (recovered S i) (Chronos.extension (recovered S) i) :=
  ⟨e.ordered unit et,fun {_} i => Chronos.qualitative (e.ordered unit et) et.translation e i⟩

end TensorOS

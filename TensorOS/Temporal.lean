module

public import TensorOS.TimePowers

@[expose] public section

/-!
# Recovery of the time-analytic Schwinger hierarchy

For every word and every real spatial configuration the function is
jointly holomorphic in all times with strictly ordered real parts. The
growth estimate is polynomial in all coordinates and the inverse of the
smallest real time gap. Spatial coordinates here remain real.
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
namespace Chronos
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {i : Fin n → Index r}

abbrev FunctionAt (n : ℕ) := Events n → (Fin n → ℂ) → ℂ
abbrev Family (r : Tag → ℕ) := ∀ {n : ℕ}, (Fin n → Index r) → FunctionAt n

structure Continues (a : Events n → ℂ) (G : FunctionAt n) : Prop where
  holomorphic : ∀ x, DifferentiableOn ℂ (G x) (tube n)
  continuous : ∀ x z, z ∈ tube n → ContinuousAt (Function.uncurry G) (x,z)
  trace : ∀ x t, StrictMono t → G x (Newton.asComplex t) = a (config x t)
  bound : Growth G
  spatial_eq : ∀ {x y}, (∀ j, spatial (x j) = spatial (y j)) → G x = G y

def extension (A : Schwinger r) : Family r := fun {n} =>
  match n with
  | 0 => fun i _ _ => A i 0
  | _+1 => fun i => combined A i

lemma empty (A : Schwinger r) (i : Fin 0 → Index r) :
    Continues (A i) (extension A i) := by
  refine ⟨fun _ => differentiableOn_const _,fun _ _ _ => continuousAt_const,
    fun x t _ => ?_,⟨1+‖A i 0‖,0,by positivity,fun x z δ _ _ _ => ?_⟩,fun _ => rfl⟩
  · exact congrArg (A i) (Subsingleton.elim _ _)
  · simp only [pow_zero,mul_one]
    exact le_add_of_nonneg_left zero_le_one

theorem continuation (g : OSGrowth S) (unit : Normalized S) (et : E1 S) (e : E2 S)
    (i : Fin n → Index r) :
    Continues (recovered S i) (extension (recovered S) i) := by
  cases n with
  | zero => exact empty _ _
  | succ n =>
    have H := e.ordered unit et
    have h := g.joint_times unit et e (Nat.succ_pos n) i (Gaps.all n)
    exact ⟨fun x _ hz => (combined_diff H et.translation (h.branches H) x hz).differentiableWithinAt,
      fun x _ hz => combined_cont H et.translation (h.branches H) x hz,
      fun x _ ht => combined_real H et.translation (h.branches H) x ht,
      combined_bound H et.translation h,fun hx => combined_spatial hx⟩

end Chronos

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r}

/-- Simultaneous time continuation from the Euclidean axioms and OS II growth. -/
theorem OSGrowth.temporal (g : OSGrowth S) (unit : Normalized S) (et : E1 S) (e : E2 S) :
    ∃ (A : Schwinger r) (G : Chronos.Family r),
      OrderedDensity S A ∧ ∀ {n : ℕ} (i : Fin n → Index r), Chronos.Continues (A i) (G i) :=
  ⟨_,_,e.ordered unit et,fun {_} i => Chronos.continuation g unit et e i⟩

end TensorOS

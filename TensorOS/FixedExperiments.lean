module

public import TensorOS.SamplingSet

@[expose] public section

/-!
# A fixed countable dictionary of Euclidean tests in each even arity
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
namespace Sampling
open Metric
open MeasureTheory
open scoped InnerProductSpace NNReal
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
    {n m : ℕ} {x : Events n} {y : Events m} {δ : ℝ}
open PositiveClock Sites
variable {z : Fin n → ℂ} (i : Fin n → Index r) (x : Events n) (p : Chart z)

def square (a : LocalTest n) : ZeroTest (n+n) :=
  ⟨reflectedProduct a.f a.f,flat_off fun _ hx => chronological_injective (by
    have hh := reflected_support hx
    simpa only [glue_first_second] using glue_ordered (a.inside hh.1) (a.inside hh.2))⟩

theorem square_compact (a : LocalTest n) : HasCompactSupport ⇑(square a).val :=
  reflected_compact a.compact a.compact

theorem square_inside (a : LocalTest n) :
    tsupport ⇑(square a).val ⊆ chronological (n+n) := by
  intro _ hx
  have hh := reflected_support (f := a.f) (g := a.f) hx
  simpa only [glue_first_second] using glue_ordered (a.inside hh.1) (a.inside hh.2)

theorem read_norm (e : E2 S) (N : ℕ) :
    reading i x p S N = ‖S (joined i i) (square (experiment x p N))‖ := by
  let a := experiment x p N
  let b := LocalTest.packet i a
  have he : ‖reflectedForm S b b‖ = ‖S (joined i i) (square a)‖ := by
    rw [reflectedForm,norm_mul,parity_norm,one_mul]
    rfl
  refine Eq.trans ?_ he
  change (reflectedForm S b b).re = ‖reflectedForm S b b‖
  rw [← e.gram,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,Complex.ofReal_re]

def test (t : Target n) (N : ℕ) : ZeroTest (n+1+(n+1)) :=
  square (experiment (Target.space t) (Target.path t) N)

def dictionary (n : ℕ) : Set (ZeroTest (n+1+(n+1))) :=
  Function.uncurry (@test n) '' (grid n ×ˢ Set.univ)

theorem dictionary_countable (n : ℕ) : (dictionary n).Countable :=
  ((countable n).prod Set.countable_univ).image _

theorem dictionary_regular {f : ZeroTest (n+1+(n+1))} (hf : f ∈ dictionary n) :
    HasCompactSupport ⇑f.val ∧ tsupport ⇑f.val ⊆ chronological (n+1+(n+1)) := by
  obtain ⟨⟨t,N⟩,_,rfl⟩ := hf
  exact ⟨square_compact _,square_inside _⟩

theorem test_limit (h : OrderedDensity S A) (et : E1 S) (e : E2 S)
    (i : Fin (n+1) → Index r) (t : Target n) :
    Tendsto (fun N => ‖S (joined i i) (test t N)‖) atTop (𝓝 (Target.measureAt e i t)) :=
  (limit i _ (Target.path t) h et e).congr'
    (Eventually.of_forall fun N => read_norm _ _ _ e N)

end Sampling

end TensorOS

module

public import TensorOS.RealDiagonalCriterion
public import TensorOS.GappedReconstruction
public import TensorOS.DensityEstimate

@[expose] public section

/-!
# The reflected packet criterion is equivalent to OS II growth

The equivalences are internal to the Euclidean side. They do not assert
that every tempered Wightman partner satisfies a factorial arity bound.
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

variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r}

/-- Arbitrary separated configurations suffice for the joint test
bound. The converse uses the localization theorem and positivity. -/
theorem density_growth_iff (h : Basic S) :
    DensityGrowth S ↔ OriginalGrowth S := by
  obtain ⟨u,e,p,s⟩ := h
  exact ⟨fun g => (g.linear (p.full_density u e s)).original,
    fun g => (g.linear.reflected u e p).density u e p s⟩

/-- Real pointwise bounds on reflected words characterize factorial
growth in the Euclidean arity. -/
theorem reflected_original_iff (h : Basic S) :
    ReflectedGrowth S ↔ OriginalGrowth S :=
  ⟨fun g => (density_growth_iff h).mp
    (g.density h.normalized h.invariance h.positive h.symmetry),
    fun g => g.linear.reflected h.normalized h.invariance h.positive⟩

/-- A countable dictionary per component word detects exactly OS II
joint growth. No cluster property or Minkowski partner is assumed. -/
theorem diagonal_original_iff (h : Basic S) :
    DiagonalGrowth S ↔ OriginalGrowth S :=
  (diagonal_growth_iff h.normalized h.invariance h.positive).trans
    (reflected_original_iff h)

theorem diagonal_linear_iff (h : Basic S) : DiagonalGrowth S ↔ OSGrowth S :=
  (diagonal_original_iff h).trans originalGrowth_iff

end TensorOS

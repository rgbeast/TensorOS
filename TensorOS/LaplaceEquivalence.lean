module

public import TensorOS.LaplaceSufficiency
public import TensorOS.Correspondence

@[expose] public section

/-!
# Exact Euclidean criterion for the range of Wick rotation

The two sides are defined by test function conditions. In particular
the Euclidean side does not quantify over analytic continuations,
Minkowski distributions, Hilbert spaces or operators.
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
open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {B : Kernels r}

theorem E1.laplace_iff (e : E1 S) : LaplaceBound S ↔ Extends S := by
  refine ⟨LaplaceBound.extension,fun h => ?_⟩
  obtain ⟨F,hm,hr⟩ := extends_iff.mp h
  exact Boundary.laplace (B := hr.boundary) ⟨F,hm,hr.represents⟩ e

theorem OSGrowth.laplace (g : OSGrowth S) (u : Normalized S) (e : E1 S) (p : E2 S) :
    LaplaceBound S :=
  e.laplace_iff.mpr (g.extension u e p)

theorem euclidean_iff : (Euclidean S ∧ LaplaceBound S) ↔
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B :=
  (and_congr_right (fun e : Euclidean S => e.invariance.laplace_iff)).trans correspondence

/-- A distributional range, with no extension hypothesis or growth in the arity. -/
abbrev SchwingerRange (r : Tag → ℕ) :=
  {S : Distributions r // Euclidean S ∧ LaplaceBound S}

def rangeEquiv (r : Tag → ℕ) : EuclideanRange r ≃ SchwingerRange r where
  toFun s := ⟨s.val,s.property.1,s.property.1.invariance.laplace_iff.mpr s.property.2⟩
  invFun s := ⟨s.val,s.property.1,(LaplaceBound.extension s.property.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The tensor analogue of the equivalence theorem, using a restriction
seminorm tested on compact, strictly ordered Euclidean probes. -/
def tensorEquiv (r : Tag → ℕ) : WightmanRange r ≃ SchwingerRange r :=
  (wickEquiv r).trans (rangeEquiv r)

theorem tensorEquiv_iff (w : WightmanRange r) (s : SchwingerRange r) :
    tensorEquiv r w = s ↔ FullBoundary s.val w.val := by
  constructor
  · rintro rfl
    exact Reverse.full w.property
  · intro h
    exact Subtype.ext ((Reverse.full w.property).left_unique h)

theorem tensorEquiv_pairing (w : WightmanRange r) (i : Fin n → Index r)
    (f : ZeroTest n) (p : RawTest n) (hp : Laplace.Represents f p) :
    (tensorEquiv r w).val i f = factors i * JointVacuum.relative (w.val i) p :=
  (Reverse.boundary w.property).laplace_pair i (w.property.kinematics.invariant i) hp

theorem tensorEquiv_operators (s : SchwingerRange r) :
    ∃ X : OperatorTheory.System r, FullBoundary s.val X.kernels ∧ X.domain = X.borchers ∧
      (∀ (a : ComponentData.TestPacket r) (x : X.domain), X.joint x a.labels a.test ∈ X.domain) ∧
      ∀ Y : OperatorTheory.System r, Y.Matches X.kernels →
        ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U := by
  obtain ⟨X,hb,h⟩ := s.property.1.operators (LaplaceBound.extension s.property.2)
  exact ⟨X,hb.full s.property.1.invariance s.property.1.symmetry,h⟩

end TensorOS

module

public import TensorOS.SpectralExtension
public import TensorOS.BoostCone

@[expose] public section

/-!
# A boost condition sufficient for full tube continuation

Only propagation of zero for a finite list of components is needed.
This avoids changing Fourier variables in a tensor-valued test. The
usual finite covariance law is recovered after analytic continuation.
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
open JointVacuum Forward
open TimeSections (up up_mem)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {G : Chronos.Family r}
  {B : ComponentData.Kernels r}

def Stable (B : ComponentData.Kernels r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (b : Space3) (f : Test n),
    (∀ j : Indices i, B (reindex i j) (transport n (changeVariables (Boost.change b n) f)) = 0) →
    B i (transport n f) = 0

theorem TimeBoundary.spectrum (h : TimeBoundary A G B) (hb : Stable B)
    (i : Fin n → Index r) : Supported (afterFirst n) (B i) := by
  apply Boost.spectral
  intro b u hu f hf hz
  rw [← suffix_read]
  apply hb i b
  intro j
  have ht := h (reindex i j)
  have hs := Rays.support _ (Boost.change_volume b n) (ht.1.ray hu)
    (ht.1.far _ (up_mem hu)) (ht.2 _ hu)
  have he := hs f hf hz
  rwa [← suffix_read,Rays.push_apply] at he

theorem TimeBoundary.extend (h : TimeBoundary A G B) (ha : OrderedDensity S A)
    (hb : Stable B) : Extends S :=
  h.extension ha (h.spectrum hb)

theorem Euclidean.from_stability (e : Euclidean S) (g : OSGrowth S)
    (hb : ∀ A G B, OrderedDensity S A → TimeBoundary A G B → Stable B) :
    ∃! W, Boundary S W ∧ ComponentData.WightmanAxioms W := by
  obtain ⟨A,G,B,ha,h⟩ := g.time_boundary e.normalized e.invariance e.positive
  exact e.reconstruct (h.extend ha (hb _ _ _ ha h))

end TensorOS

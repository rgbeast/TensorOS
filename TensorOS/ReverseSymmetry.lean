module

public import TensorOS.PointCovariance
public import TensorOS.PointGeometry

@[expose] public section

/-!
# Euclidean distribution axioms from the Wightman hierarchy

Normalization, translations, SO(4) and permutation symmetry hold on
the entire test space. All integrals here are absolutely convergent.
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
open MeasureTheory Separated ComponentData
open Fields (Args basis)
open JointVacuum (chamber)
namespace Reverse
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {F : AnalyticData.Family r} {x : Events n}
variable (h : WightmanAxioms B)

theorem empty (h : WightmanAxioms B) (i : Fin 0 → Index r) (x : Events 0) :
    point h i x = 1 := by
  let F : AnalyticData.Family r := AnalyticData.canonical B
  have hr : AnalyticData.Represents F B := AnalyticData.canonical_represents h.spectrum
  have hu : AnalyticData.Normalized F := hr.normalized_iff.mpr h.normalized
  rw [ordered h hr i (fun k => Fin.elim0 k),euclideanTrace,
    show wick x = 0 from Subsingleton.elim _ _]
  have he := hu i
  rw [factors,Finset.prod_of_isEmpty,one_mul]
  exact he

theorem normalized (h : WightmanAxioms B) : Normalized (construct h) :=
  PointOS.normalized (A := point h) (moderate h) fun i => empty h i 0

theorem translation (h : WightmanAxioms B) : E1a (construct h) :=
  PointOS.translate (A := point h) (moderate h) fun {_} v i {_} hx => translate h v i hx

theorem invariance (h : WightmanAxioms B) : E1 (construct h) :=
  PointOS.invariance (A := point h) (moderate h) (translation h)
    fun {_ _} hu i {_} hx => rotation h hu i hx

theorem symmetry (h : WightmanAxioms B) : E3 (construct h) :=
  PointOS.symmetry (A := point h) (moderate h) fun {_} σ i {x} _ => permute h σ i x

theorem full (h : WightmanAxioms B) : FullBoundary (construct h) B :=
  (boundary h).full (invariance h) (symmetry h)

end Reverse

end TensorOS

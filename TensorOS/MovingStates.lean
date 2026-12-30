module

public import TensorOS.MovingLimit
public import TensorOS.SectorData

@[expose] public section

/-!
# Uniform bounds and clustering at simultaneous spatial and time separation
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
open scoped InnerProductSpace

theorem simultaneous : MixedDecay (point h) :=
  mixed_of_spatial (positive h) (translation h) (density h) (fun a b _ hd => spatial_limit h a b hd)

def sectors : SectorData r :=
  ⟨construct h,normalized h,invariance h,positive h,symmetry h,
    (simultaneous h).transfer (density h)
      (E2.full_density (positive h) (normalized h) (invariance h) (symmetry h)).ordered⟩

end Reverse

end TensorOS

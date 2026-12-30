module

public import AllRotations
public import LiftDynamics

@[expose] public section

/-!
# Every external sector at once, including all mixed basis words
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ClaySpecSmearedField4D Aperanton.LatticeGaugeModel4D
open Aperanton.OSGlobalPoincareGroupLaw4D Aperanton.OSRealTime
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open TensorWightman TensorWightman.QFT TensorOS TensorOS.CompactOS
open TensorWightman.QFT.Scalar.TimeFirst (Test Events square spaceSq transport)
open TensorWightman.QFT.Fields (Index)
open TensorWightman.QFT.ComponentData (Indices reindex Kernels Kinematics)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace AperantonAudit

variable {n m : ℕ} {Tag : Type} {ρ : Tag → ℕ}
  {S : ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {M : ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {θ : FullChannelIdx4D → ℝ} {σ : Index ρ → FullChannelIdx4D}
  (A : MCTensorSO4System S M θ)
  (r : ∀ n (a : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
    M n a (offDiagO4N n thetaMat4D F) = ((∏ j, θ (a j) : ℝ) : ℂ) * M n a F)

open Aperanton.LorentzForwardTube4D Matrix
open Aperanton.ContinuumO4Restoration4D
open TensorWightman.QFT.Scalar.TimeFirst (Mat)
open TensorOS.Cartesian
namespace AllSectors

def family : Cartesian.Family A.SectorIdx := ⟨A.secDim,action A⟩

def data : Shell.Forms (family A).Label :=
  fun n a => coreForms M n (A.basisChan ∘ a)

abbrev rank := (family A).rank
abbrev arrays : CompactOS.Data (rank A) := (family A).lift (data A)

abbrev zeroRank : (family A).Label → ℕ := fun _ => 0

def label (a : (family A).Label) : Index (zeroRank A) := ⟨a,Fin.elim0⟩

def read (i : Index (zeroRank A)) := A.basisChan i.1

theorem channels : Shell.Channels (data A) := by
  obtain ⟨C,p,hC,hg⟩ := native_channels A
  exact ⟨C ∘ A.basisChan,p ∘ A.basisChan,fun i => hC _,fun hn i => hg hn (A.basisChan ∘ i)⟩

theorem invariant : (family A).Invariant (data A) := by
  refine ⟨fun a f => A.hmc_os.2.1 _ (convertTest 0 f),?_,?_,?_⟩
  · intro n a
    exact input_translation A (read A) (label A ∘ a)
  · intro n a
    exact input_symmetry A (read A) (label A ∘ a)
  intro n a R f g h
  have he := A.hSchwinger_so4_basis n a R (convertTest n f)
  have hf : offDiagO4N n ⟨R.1,R.2.1⟩ (convertTest n f) = convertTest n g :=
    Subtype.ext (SchwartzMap.ext fun x => (h x).symm)
  rw [hf] at he
  exact he

theorem uniform : Shell.Uniform (data A) :=
  ((family A).growth_iff _).mp ((family A).lift_growth _ (channels A))

theorem all_channels : Shell.Channels (fun _ => arrays A) :=
  ((family A).channels_iff _).mpr (channels A)

theorem back : (family A).back.apply (fun _ => arrays A) = data A :=
  (family A).readback _

end AllSectors

#print axioms AllSectors.channels
#print axioms AllSectors.invariant
#print axioms AllSectors.uniform
#print axioms AllSectors.all_channels
#print axioms AllSectors.back

end AperantonAudit

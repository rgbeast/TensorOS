module

public import AllKernels

@[expose] public section

/-!
# Equality on all native channels and unrestricted approach to the boundary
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

open Aperanton.OffDiagTubePolyBoundAndLocality4D
open TensorOS.Separated
open TensorWightman.QFT.JointVacuum (Functional relative)
variable {X : Distributions (rank A)} {B : Kernels (rank A)}
  (e : @Eq (CompactOS.Data (rank A)) (CompactOS.restrict X) (arrays A))

include r e

theorem represents (b : FullBoundary X B) (a : Fin (m+1) → FullChannelIdx4D) :
    Forward.Represents (afterFirst (m+1)) (liftKernel A r a) (decoded A B a) :=
  let H := supported A b a
  let h := same_tube A r e b a
  ⟨H,H.full_boundary.congr h.symm,h⟩

theorem positive_order (b : FullBoundary X B) (a : Fin (m+1) → FullChannelIdx4D)
    (f : Test (m+1)) : W A r _ a f = decoded A B a (transport _ f) := by
  have hη := timeAxisEta_mem_forwardCone4D
  have ht := heights_mem hη m
  apply tendsto_nhds_unique (boundary A r m a _ hη f)
  apply ((represents A r e b a).boundary.ray ht f).congr'
  filter_upwards with ε
  rw [Forward.evaluate]
  apply integral_congr_ae
  filter_upwards with x
  rw [liftKernel,same_height,mul_comm]

theorem identity (b : FullBoundary X B) (h : Kinematics B)
    (a : Fin n → FullChannelIdx4D) (f : Test n) : W A r _ a f = decoded A B a (transport _ f) := by
  cases n with
  | succ m => exact positive_order A r e b a f
  | zero =>
    have hv := (boundaryDistOfTubeMixed_zero_and_shift (mcSystemTubeKernel A r)
      (mcSystemTubeKernel_differentiableOn A r)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound A r)).1 a f
    have he : transport 0 f = f 0 • JointVacuum.product 0 := by
      apply SchwartzMap.ext
      intro x
      rw [_root_.smul_apply,JointVacuum.empty_product,smul_eq_mul,mul_one]
      exact congrArg f (Subsingleton.elim _ _)
    refine hv.trans ?_
    let u : choices A a := fun k => Fin.elim0 k
    let v : (family A).Options (value A u) := fun k => Fin.elim0 k
    let t : Terms A a := ⟨u,v⟩
    have ht : ∀ z : Terms A a, z = t := by
      rintro ⟨u',v'⟩
      obtain rfl : u' = u := Subsingleton.elim _ _
      exact congrArg (Sigma.mk u) (Subsingleton.elim _ _)
    rw [decoded_apply,Finset.sum_eq_single t]
    · simp only [he,phaseCoeff,weight,coeff,coefficient,Cartesian.Family.scalar,factors,
        Finset.prod_of_isEmpty,Complex.ofReal_one,one_mul,map_smul,h.normalized,smul_eq_mul,mul_one]
    · exact fun z _ hn => False.elim (hn (ht z))
    simp

theorem limit (b : FullBoundary X B)
    (a : Fin (m+1) → FullChannelIdx4D) (f : Test (m+1)) :
    Tendsto (fun y : Events (m+1) =>
      ∫ x, f x * liftKernel A r a (Forward.point x y))
      (𝓝[Forward.Directions (afterFirst (m+1))] 0) (𝓝 (W A r (m+1) a f)) := by
  rw [positive_order A r e b a f]
  apply ((represents A r e b a).boundary f).congr'
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm _ _

end AllSectors

#print axioms AllSectors.represents
#print axioms AllSectors.positive_order
#print axioms AllSectors.identity
#print axioms AllSectors.limit

end AperantonAudit

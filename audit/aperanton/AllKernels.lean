module

public import AllWords

@[expose] public section

/-!
# One spectral expression for every external channel word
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

def phaseCoeff {a : Fin n → FullChannelIdx4D} (t : Terms A a) :=
  weight θ a * coeff A t * factors (source A t)

def decoded (B : Kernels (rank A)) (a : Fin n → FullChannelIdx4D) : Functional n :=
  ∑ t : Terms A a, phaseCoeff A t • B (source A t)

theorem decoded_apply (a : Fin n → FullChannelIdx4D) (f : Test n) :
    decoded A B a (transport n f) =
      ∑ t : Terms A a, phaseCoeff A t * B (source A t) (transport n f) := by
  simp only [decoded,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]

theorem relative_decoded (a : Fin n → FullChannelIdx4D) (f : TensorWightman.Tube.RawTest n) :
    relative (decoded A B a) f =
      ∑ t : Terms A a, phaseCoeff A t * relative (B (source A t)) f := by
  simp only [decoded,relative,ContinuousLinearMap.comp_apply,_root_.sum_apply,
    _root_.smul_apply,smul_eq_mul]

theorem supported (b : FullBoundary X B) (a : Fin n → FullChannelIdx4D) :
    Forward.Supported (afterFirst n) (decoded A B a) := by
  obtain ⟨F,_,h⟩ := b
  intro f hf hg
  rw [relative_decoded]
  exact Finset.sum_eq_zero fun t _ => by rw [show relative (B (source A t)) f = 0 from (h (source A t)).supported f hf hg,mul_zero]

def kernel (B : Kernels (rank A)) (a : Fin n → FullChannelIdx4D) :=
  Forward.kernel (afterFirst n) (decoded A B a)

theorem kernel_sum (a : Fin n → FullChannelIdx4D) (z : ComplexPoints n) :
    kernel A B a z =
      ∑ t : Terms A a, phaseCoeff A t * AnalyticData.canonical B (source A t) z :=
  relative_decoded A a _

theorem kernel_wick {F : AnalyticData.Family (rank A)}
    (u : AnalyticData.Represents F B) (a : Fin n → FullChannelIdx4D)
    {x : Events n} (h : x ∈ chronological n) :
    kernel A B a (wick x) =
      ∑ t : Terms A a, weight θ a * coeff A t * euclideanTrace F (source A t) x := by
  rw [kernel_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he : F (source A t) (wick x) = AnalyticData.canonical B (source A t) (wick x) :=
    (u (source A t)).agrees (wick_mem.mpr h)
  rw [euclideanTrace,he,phaseCoeff,mul_assoc _ (factors _) _]

include e

theorem ordered_kernel (b : FullBoundary X B) (a : Fin n → FullChannelIdx4D)
    (g : OffDiagSchwartzSubmodule n) (hs : tsupport ⇑g.val ⊆ chronological n) :
    weight θ a * M n a g = ∫ x, kernel A B a (wick x) * g.val x := by
  obtain ⟨F,h,u⟩ := b
  let c (t : Terms A a) := weight θ a * coeff A t
  have hi (t : Terms A a) (_ : t ∈ Finset.univ) :=
    (h.integrable (source A t) (flatTest g)).const_mul (c t)
  rw [euclidean A e,Finset.mul_sum]
  calc
    _ = ∑ t : Terms A a, ∫ x, c t * (euclideanTrace F (source A t) x * (flatTest g).val x) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [integral_const_mul,← h.pair]
      exact (mul_assoc _ _ _).symm
    _ = _ := by
      rw [← integral_finsetSum _ hi]
      apply integral_congr_ae
      filter_upwards with x
      change (∑ t : Terms A a, c t * (euclideanTrace F (source A t) x * g.val x)) = _
      by_cases he : g.val x = 0
      · simp [he]
      rw [kernel_wick A u a (hs (subset_tsupport _ he)),Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

include r in
theorem same_tube (b : FullBoundary X B) (a : Fin (m+1) → FullChannelIdx4D) :
    EqOn (liftKernel A r a) (kernel A B a) (tube (m+1)) := by
  have hk := lift_holomorphic A r a
  have ht : DifferentiableOn ℂ (kernel A B a) (tube (m+1)) := Forward.kernel_holomorphic _ _
  refine wick_unique hk ht ?_
  have h : EqOn (fun x => liftKernel A r a (wick x)) (fun x => kernel A B a (wick x))
      (chronological (m+1)) := by
    refine TensorOS.recover (chronological_open _) (fun _ => chronological_injective)
      (hk.continuousOn.comp (wick_continuous _).continuousOn (fun _ hx => wick_mem.mpr hx))
      (ht.continuousOn.comp (wick_continuous _).continuousOn (fun _ hx => wick_mem.mpr hx)) ?_
    intro f hc hs
    let g : OffDiagSchwartzSubmodule (m+1) :=
      ⟨f.val,(test_iff _).mpr ⟨hc,fun _ ht => chronological_injective (hs ht)⟩⟩
    have ho : ∀ x, g.val x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0 :=
      fun x hx j => sub_pos.mpr ((show StrictMono (fun k => x k 0) from
        hs (subset_tsupport ⇑f.val hx)) (show j.castSucc < j.succ from Fin.castSucc_lt_succ))
    calc
      _ = ∫ x, g.val x * mcSystemTubeKernel A r m a (wickDiff m x) := by
        apply integral_congr_ae
        filter_upwards with x
        rw [liftKernel,same_wick,mul_comm]
      _ = weight θ a * M _ a g := (ordered A r m a g ho).2.symm
      _ = _ := ordered_kernel A e b a g hs
  exact fun _ hx => h hx

end AllSectors

#print axioms AllSectors.decoded_apply
#print axioms AllSectors.supported
#print axioms AllSectors.kernel_sum
#print axioms AllSectors.kernel_wick

#print axioms AllSectors.ordered_kernel
#print axioms AllSectors.same_tube

end AperantonAudit

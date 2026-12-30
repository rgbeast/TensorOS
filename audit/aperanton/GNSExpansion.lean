module

public import GNSPair

@[expose] public section

/-!
# Totality and per-slot expansion for physical channel states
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

open TensorOS.Cartesian
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open TensorWightman.QFT.JointVacuum (JointTest cross join_order)
open TensorWightman.QFT.Scalar.TimeFirst (conjTensorProduct pull)
open TensorWightman.QFT.ComponentData (TestPacket mixed WightmanAxioms)
open TensorOS.Separated
namespace AllSectors.GNS
variable {X : Distributions (rank A)} {B : Kernels (rank A)}
  (e : @Eq (CompactOS.Data (rank A)) (CompactOS.restrict X) (arrays A))

open JointVacuum (PositionPacket)

def generators (p : PositionPacket FullChannelIdx4D) : H A r := nativeKet A r p.labels p.test

theorem native_total : Last.Total (generators A r) := by
  apply (mcGNSState_dense (W A r) (AperantonAudit.positive A r)).mono
  apply Submodule.span_le.mpr
  intro v hv
  obtain ⟨n,hv⟩ := Set.mem_iUnion.mp hv
  obtain ⟨a,f,rfl⟩ := Set.mem_iUnion.mp hv
  have h : generators A r ⟨n,a,transport n f⟩ ∈
      Submodule.span ℂ (range (generators A r)) :=
    Submodule.subset_span (mem_range_self _)
  have g := Submodule.smul_mem _ (weight θ a) h
  simp only [generators,nativeKet,ContinuousLinearEquiv.symm_apply_apply,
    smul_inv_smul₀ (weight_ne θ a)] at g
  exact g

theorem normalized_slots : Expands A (normalized A r (n := n)) := by
  obtain ⟨_,⟨t,h,_,_,⟨b,k,_⟩,_⟩,_⟩ := CompactOS.reconstruct (strong A r)
  intro a l
  refine ((link A r t b k h a).eq_iff (Link.mix
    (fun u : islot A (a l) => link A r t b k h (update a l (A.basisChan u.val)))
    (fun u => (A.toBasis (a l) u.val : ℂ)))).mp ?_
  exact expands_core A a l

lemma append_update (a : Fin n → FullChannelIdx4D) (b : Fin m → FullChannelIdx4D)
    (k : Fin m) (c : FullChannelIdx4D) :
    update (Fin.append a b) (Fin.natAdd n k) c = Fin.append a (update b k c) := by
  funext l
  cases l using Fin.addCases with
  | left i =>
    have h : Fin.castAdd m i ≠ Fin.natAdd n k := fun e =>
      (show i.val ≠ n + k.val by omega) (congrArg Fin.val e)
    rw [update_of_ne h,Fin.append_left,Fin.append_left]
  | right i =>
    by_cases e : i = k
    · subst i
      rw [Fin.append_right,update_self,update_self]
    rw [update_of_ne (show Fin.natAdd n i ≠ Fin.natAdd n k from
      fun eq => e (Fin.natAdd_injective m n eq)),Fin.append_right,Fin.append_right,
      update_of_ne e]

theorem joined_slots (a : Fin n → FullChannelIdx4D) :
    Expands A (fun b : Fin m → FullChannelIdx4D => normalized A r (joined a b)) := by
  intro b k
  have h := normalized_slots A r (Fin.append (a ∘ Fin.rev) b) (Fin.natAdd n k)
  rw [Fin.append_right] at h
  simp only [append_update] at h
  simp only [joined,join_order]
  exact h

theorem vector_slots (g : JointTest m) :
    Expands A (fun b : Fin m → FullChannelIdx4D => nativeKet A r b g) := by
  intro b k
  apply sub_eq_zero.mp
  apply (native_total A r).test
  rintro ⟨n,a,f⟩
  simp only [generators,inner_sub_right,inner_sum,inner_smul_right,native_inner]
  have hu := joined_slots A r a b k
  dsimp only at hu
  rw [hu]
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply sub_eq_zero.mpr
  exact Finset.sum_congr rfl fun u _ => by ring

def packed (i : Fin n → Index (rank A)) (f : JointTest n) : H A r :=
  (family A).combine (fun a => nativeKet A r (A.basisChan ∘ a) f) i

theorem native_expansion (a : Fin n → FullChannelIdx4D) (f : JointTest n) :
    nativeKet A r a f = ∑ t : Terms A a, coeff A t • packed A r (source A t) f :=
  expansion A _ (vector_slots A r f) a

end AllSectors.GNS

#print axioms AllSectors.GNS.native_total
#print axioms AllSectors.GNS.normalized_slots
#print axioms AllSectors.GNS.joined_slots
#print axioms AllSectors.GNS.vector_slots
#print axioms AllSectors.GNS.native_expansion

end AperantonAudit

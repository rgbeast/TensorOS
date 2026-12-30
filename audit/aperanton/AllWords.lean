module

public import AllDynamics

@[expose] public section

/-!
# Assemble the independent basis expansions at all slots of a word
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

abbrev islot (c : FullChannelIdx4D) := ↥(A.toBasis c).support

abbrev choices (a : Fin n → FullChannelIdx4D) := ∀ k, islot A (a k)
def value {a : Fin n → FullChannelIdx4D} (u : choices A a) : Fin n → (family A).Label :=
  fun k => (u k).val

def coefficient (a : Fin n → FullChannelIdx4D) (u : choices A a) : ℂ :=
  ∏ k, (A.toBasis (a k) (u k).val : ℂ)

variable {V : Type} [AddCommMonoid V] [Module ℂ V]

def Expands (F : (Fin n → FullChannelIdx4D) → V) : Prop :=
  ∀ (a : Fin n → FullChannelIdx4D) (k : Fin n),
    F a = ∑ u : islot A (a k),
      (A.toBasis (a k) u.val : ℂ) • F (Function.update a k (A.basisChan u.val))

def prepend (c : FullChannelIdx4D) (a : Fin n → FullChannelIdx4D) :=
  Fin.cons (α := fun _ => FullChannelIdx4D) c a

lemma tail {F : (Fin (n+1) → FullChannelIdx4D) → V} (h : Expands A F)
    (c : FullChannelIdx4D) : Expands A (F ∘ prepend c) := by
  intro a k
  simp only [Function.comp_apply,prepend,Fin.cons_update]
  exact h _ k.succ

theorem all_slots (F : (Fin n → FullChannelIdx4D) → V) (h : Expands A F)
    (a : Fin n → FullChannelIdx4D) :
    F a = ∑ u : choices A a, coefficient A a u • F (A.basisChan ∘ value A u) := by
  induction n with
  | zero =>
    let : Unique (choices A a) := by unfold choices; infer_instance
    rw [Fintype.sum_unique]
    simp only [coefficient,Finset.prod_of_isEmpty,one_smul]
    exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    let b := Fin.tail a
    let U := Fin.consEquiv (fun k => islot A (a k))
    rw [← Equiv.sum_comp U,Fintype.sum_prod_type,h a 0]
    refine Finset.sum_congr rfl fun u _ => ?_
    let c := A.basisChan u.val
    have hu : Function.update a 0 c = prepend c b := by
      unfold prepend b
      simpa only [Fin.cons_self_tail] using
        Fin.update_cons_zero (α := fun _ => FullChannelIdx4D) (a 0) (Fin.tail a) c
    rw [hu,show F (prepend c b) = _ from ih (F ∘ prepend c) (tail A h c) b,Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hc : coefficient A a (U (u,v)) = (A.toBasis (a 0) u.val : ℂ) * coefficient A b v := by
      unfold coefficient
      rw [Fin.prod_univ_succ]
      rfl
    have he : A.basisChan ∘ value A (U (u,v)) = prepend c (A.basisChan ∘ value A (a := b) v) := by
      funext k
      cases k using Fin.cases <;> rfl
    rw [hc,he,smul_smul]
    rfl

abbrev Terms (a : Fin n → FullChannelIdx4D) :=
  Σ u : choices A a, (family A).Options (value A u)

def source {a : Fin n → FullChannelIdx4D} (t : Terms A a) :=
  (family A).tensorWord (value A t.1) t.2

def coeff {a : Fin n → FullChannelIdx4D} (t : Terms A a) :=
  coefficient A a t.1 * ((family A).scalar (value A t.1) t.2 : ℂ)

theorem expansion (F : (Fin n → FullChannelIdx4D) → V) (h : Expands A F)
    (a : Fin n → FullChannelIdx4D) :
    F a = ∑ t : Terms A a, coeff A t •
      (family A).combine (fun l => F (A.basisChan ∘ l)) (source A t) := by
  rw [all_slots A F h a,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  let G := fun l : Fin n → (family A).Label => F (A.basisChan ∘ l)
  change _ • G (value A u) = _
  rw [← (family A).decode_combine G,Cartesian.Family.decode,Finset.smul_sum]
  simp only [smul_smul]
  rfl

theorem expands_core : Expands A (coreForms M n) := by
  intro a k
  apply LinearMap.ext
  intro f
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,smul_eq_mul]
  refine (A.hToBasis_schwinger n a k (convertTest n f)).trans ?_
  rw [← Finset.sum_attach]
  rfl

theorem core (a : Fin n → FullChannelIdx4D) :
    coreForms M n a = ∑ t : Terms A a, coeff A t • arrays A (source A t) :=
  expansion A _ (expands_core A) a

theorem euclidean {X : Distributions (rank A)}
    (e : @Eq (CompactOS.Data (rank A)) (CompactOS.restrict X) (arrays A))
    (a : Fin n → FullChannelIdx4D) (f : OffDiagSchwartzSubmodule n) :
    M n a f = ∑ t : Terms A a, coeff A t * X (source A t) (flatTest f) := by
  have h := congrArg (fun L : CoreForm n => L ((convertTest n).symm f)) (core A a)
  rw [LinearMap.sum_apply] at h
  refine h.trans (Finset.sum_congr rfl fun t _ => ?_)
  exact congrArg (coeff A t * ·)
    (congrArg (fun P : CompactOS.Data (rank A) => P (source A t) ((convertTest n).symm f)) e.symm)

def wordState (s : Slab n) (a : Fin n → FullChannelIdx4D) :=
  mcChainVec A.hmc_os (⟨n,a,s.f,s.window.low,s.window.high,(common_radius s).choose,
    (common_radius s).choose_spec.1,s.real,(common_radius s).choose_spec.2,s.inside,
    s.window.positive,s.window.nonempty,s.window.separated⟩ : MCPChain FullChannelIdx4D)

theorem expands_state (s : Slab n) : Expands A (wordState A s) := by
  intro a k
  unfold wordState
  rw [mcChainVec_slot_basis_eq A _ k,← Finset.sum_attach]
  rfl

theorem state (s : Slab n) (a : Fin n → FullChannelIdx4D) :
    wordState A s a = ∑ t : Terms A a, coeff A t • states A ⟨n,source A t,s⟩ :=
  expansion A _ (expands_state A s) a

end AllSectors

#print axioms AllSectors.tail
#print axioms AllSectors.all_slots

#print axioms AllSectors.expansion
#print axioms AllSectors.core
#print axioms AllSectors.euclidean
#print axioms AllSectors.state

end AperantonAudit

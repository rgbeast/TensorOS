module

public import CoreInput

@[expose] public section

/-!
# The same Gram form on the slab generators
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

lemma same_reflection (v : Spacetime4) : timeReflEquiv4 v = reflect v := by
  funext μ
  change (if μ = 0 then -v 0 else v μ) = if μ = 0 then -v μ else v μ
  by_cases he : μ = 0 <;> simp [he]

lemma slab_real (p : Slab n) (i : Fin n) (v : Spacetime4) :
    conj (p.f i v) = p.f i v := by
  apply Complex.ext <;> simp [p.real]

lemma same_pair (σ : Index ρ → FullChannelIdx4D) (a b : CompactOS.Chain ρ) :
    timeOrderedOSPairOffDiag (mcToPChain (toChain σ a)).toChain
        (mcToPChain (toChain σ b)).toChain = convertTest _ (a.pair b) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  rw [timeOrderedOSPairOffDiag_apply,Fin.prod_univ_add]
  change Events (a.size+b.size) at x
  change (∏ i : Fin a.size, Fin.append (fun j => reflFn (a.slab.f (Fin.rev j))) b.slab.f
      (Fin.castAdd b.size i) (x (Fin.castAdd b.size i))) *
    (∏ i : Fin b.size, Fin.append (fun j => reflFn (a.slab.f (Fin.rev j))) b.slab.f
      (Fin.natAdd a.size i) (x (Fin.natAdd a.size i))) =
    reflectedProduct a.slab.test b.slab.test x
  rw [TensorOS.reflected_apply]
  simp only [Fin.append_left,Fin.append_right,reflFn_apply,same_reflection,
    Slab.test,CompactOS.product_apply,map_prod,slab_real]
  congr 1
  refine (Finset.prod_congr rfl ?_).trans (Equiv.prod_comp Fin.revPerm
    (fun j : Fin a.size => a.slab.f j (first a.size b.size x j)))
  intro i _
  simp [first]

def CorrectParity (θ : FullChannelIdx4D → ℝ) (σ : Index ρ → FullChannelIdx4D) :=
  ∀ k, (θ (σ k) : ℂ) = ∏ l, signIndex (k.2 l)

include A in
theorem channel_parity : CorrectParity θ channel := by
  rintro ⟨s,u⟩
  cases s with
  | scalar => simp [channel,A.hθ_tag,tagThetaSign4D,rank]
  | stress =>
    change Fin 2 → Fin 4 at u
    simp [channel,A.hθ_tag,tagThetaSign4D,rank,signIndex,Fin.prod_univ_two,apply_ite Complex.ofReal]
  | curvature =>
    change Fin 4 → Fin 4 at u
    simp [channel,A.hθ_tag,tagThetaSign4D,rank,signIndex,Fin.prod_univ_four,apply_ite Complex.ofReal]

lemma parity_word (h : CorrectParity θ σ) (a : CompactOS.Chain ρ) :
    ((∏ i : Fin (toChain σ a).1, θ ((toChain σ a).2.1 (Fin.rev i)) : ℝ) : ℂ) =
      parity a.labels := by
  change ((∏ i : Fin a.size, θ (σ (a.labels (Fin.rev i))) : ℝ) : ℂ) = _
  rw [show (∏ i : Fin a.size, θ (σ (a.labels (Fin.rev i)))) =
    ∏ i, θ (σ (a.labels i)) from
      Equiv.prod_comp Fin.revPerm (fun i => θ (σ (a.labels i))),Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => h (a.labels i)

theorem same_gram (h : CorrectParity θ σ) (a b : CompactOS.Chain ρ) :
    mcPairVal M θ (toChain σ a) (toChain σ b) = gram (input M σ) a b := by
  rw [mcPairVal,parity_word h,same_word,same_pair]
  rfl

/-- The isometry on these generators uses the Euclidean vectors before
the time-index Wick phases are applied. -/
def vector (σ : Index ρ → FullChannelIdx4D) (a : CompactOS.Chain ρ) :
    OSHilbertC (mcOSData A.hmc_os) :=
  Cx.ofReal (osEmbed (mcOSData A.hmc_os) (Finsupp.single (toChain σ a) 1))

include r in
theorem vector_inner (h : CorrectParity θ σ) (a b : CompactOS.Chain ρ) :
    ⟪vector A σ a,vector A σ b⟫_ℂ = gram (input M σ) a b := by
  rw [vector,vector,Cx.inner_ofReal,osEmbed_inner]
  change ((mcForm M θ (Finsupp.single (toChain σ a) 1)
    (Finsupp.single (toChain σ b) 1) : ℝ) : ℂ) = _
  rw [mcForm_single,one_mul,one_mul]
  exact (mcPairVal_symm_of_perm_theta A.hmc_os.1 A.hPerm_mix r A.hReal_mix _ _).2.trans
    (same_gram h _ _)

include A r in
theorem input_positive (h : CorrectParity θ σ) : CompactOS.Positive (input M σ) :=
  matrix_of_vectors (vector A σ) (vector_inner A r h)

#print axioms same_pair
#print axioms channel_parity
#print axioms same_gram
#print axioms vector_inner
#print axioms input_positive

end AperantonAudit

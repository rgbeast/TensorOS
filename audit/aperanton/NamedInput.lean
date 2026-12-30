module

public import NamedBasis

@[expose] public section

/-!
# Euclidean data and reflection positivity on all four named sectors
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

def namedInput (M : ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) :
    CompactOS.Data namedRank := fun {_} i => amp i • input M select i

lemma named_apply (i : Fin n → Index namedRank) (f : CoreTest n) :
    namedInput M i f = amp i * input M select i f := rfl

include A in
theorem named_growth : Growth (namedInput M) := by
  intro T ht
  obtain ⟨D,a,b,hD,h⟩ := input_growth A select T ht
  refine ⟨D,a,b,hD,?_⟩
  intro n hn i hi δ R hδ hd hR f hs
  rw [named_apply,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (amp_bound i)).trans
    (h hn i hi hδ hd hR f hs)

include A in
theorem named_unit : UnitValue (namedInput M) := by
  intro i f
  rw [named_apply,amp,Finset.prod_of_isEmpty,one_mul]
  exact input_unit A select i f

include A in
theorem named_translation (i : Fin n → Index namedRank) (v : Spacetime4) (f g : CoreTest n)
    (e : ∀ x, g.val x = f.val (fun k => x k + v)) :
    namedInput M i f = namedInput M i g := by
  rw [named_apply,named_apply,input_translation A select i v f g e]

include A in
theorem named_symmetry (i : Fin n → Index namedRank) (τ : Equiv.Perm (Fin n))
    (f g : CoreTest n) (e : ∀ y, g.val y = f.val (y ∘ τ.symm)) :
    namedInput M (i ∘ τ) g = namedInput M i f := by
  have he : amp (i ∘ τ) = amp i := Equiv.prod_comp τ (fun k => coeff (i k))
  rw [named_apply,named_apply,he,input_symmetry A select i τ f g e]

include A in
lemma named_parity (a : CompactOS.Chain namedRank) (ha : amp a.labels ≠ 0) :
    ((∏ i : Fin (toChain select a).1, θ ((toChain select a).2.1 (Fin.rev i)) : ℝ) : ℂ) =
      parity a.labels := by
  change ((∏ i : Fin a.size, θ (select (a.labels (Fin.rev i))) : ℝ) : ℂ) = _
  rw [show (∏ i : Fin a.size, θ (select (a.labels (Fin.rev i)))) =
      ∏ i, θ (select (a.labels i)) from
    Equiv.prod_comp Fin.revPerm (fun i => θ (select (a.labels i))),Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => named_sign A _ ?_
  exact Finset.prod_ne_zero_iff.mp ha i (Finset.mem_univ i)

def namedVector (a : CompactOS.Chain namedRank) :
    OSHilbertC (mcOSData A.hmc_os) := amp a.labels • vector A select a

include r in
theorem named_inner (a b : CompactOS.Chain namedRank) :
    ⟪namedVector A a,namedVector A b⟫_ℂ = gram (namedInput M) a b := by
  rw [namedVector,namedVector,inner_smul_left,inner_smul_right,amp_real,gram,named_apply,amp_join]
  by_cases ha : amp a.labels = 0
  · simp [ha]
  have hv : ⟪vector A select a,vector A select b⟫_ℂ =
      mcPairVal M θ (toChain select a) (toChain select b) := by
    rw [vector,vector,Cx.inner_ofReal,osEmbed_inner]
    change ((mcForm M θ (Finsupp.single (toChain select a) 1)
      (Finsupp.single (toChain select b) 1) : ℝ) : ℂ) = _
    rw [mcForm_single,one_mul,one_mul]
    exact (mcPairVal_symm_of_perm_theta A.hmc_os.1 A.hPerm_mix r A.hReal_mix _ _).2
  have hg : mcPairVal M θ (toChain select a) (toChain select b) =
      parity a.labels * input M select (joined a.labels b.labels) (a.pair b) := by
    rw [mcPairVal,named_parity A a ha,same_word,same_pair]
    rfl
  rw [hv,hg]
  ring

include A r in
theorem named_positive : CompactOS.Positive (namedInput M) :=
  matrix_of_vectors (namedVector A) (named_inner A r)

#print axioms named_growth
#print axioms named_unit
#print axioms named_translation
#print axioms named_symmetry
#print axioms named_inner
#print axioms named_positive

end AperantonAudit

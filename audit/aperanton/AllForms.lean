module

public import AllTwist

@[expose] public section

/-!
# Symmetrizing all mixed distributions preserves the native real Hilbert kernel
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

abbrev ListData := MCPChain FullChannelIdx4D

def tested (P Q : ListData) : OffDiagSchwartzSubmodule (P.1+Q.1) :=
  timeOrderedOSPairOffDiag (mcToPChain P).toChain (mcToPChain Q).toChain

def testedFactors (P Q : ListData) :=
  Fin.append (fun i : Fin P.1 => reflFn (P.2.2.1 i.rev)) Q.2.2.1

lemma tested_apply (P Q : ListData) (x : Events (P.1+Q.1)) :
    (tested P Q).val x = ∏ i, testedFactors P Q i (x i) :=
  timeOrderedOSPairOffDiag_apply _ _ _

lemma swap_test (P Q : ListData) (x : Events (Q.1+P.1)) :
    (tested Q P).val x = (turn _ (tested P Q)).val (x ∘ swapReflected P.1 Q.1) := by
  rw [turn_apply,tested_apply,tested_apply,← Equiv.prod_comp (swapReflected P.1 Q.1)]
  refine Finset.prod_congr rfl fun k _ => ?_
  cases k using Fin.addCases <;>
    simp [testedFactors,TensorOS.theta,swapReflected_left,swapReflected_right,reflFn_apply,
      same_reflection]

lemma swap_label (P Q : ListData) (i : Fin (P.1+Q.1)) :
    mcPairChan Q P (swapReflected _ _ i) = mcPairChan P Q i := by
  cases i using Fin.addCases <;>
    simp [mcPairChan,swapReflected_left,swapReflected_right]

include A in
lemma exchange (a : Fin n → FullChannelIdx4D) (b : Fin m → FullChannelIdx4D)
    (σ : Fin n ≃ Fin m) (f : OffDiagSchwartzSubmodule n) (g : OffDiagSchwartzSubmodule m)
    (hi : ∀ k, b (σ k) = a k) (hg : ∀ x, g.val x = f.val (x ∘ σ)) :
    M m b g = M n a f := by
  have e := Fin.equiv_iff_eq.mp (Nonempty.intro σ)
  subst m
  have hl : b = a ∘ σ.symm := by
    funext k
    exact (congrArg b (σ.apply_symm_apply k)).symm.trans (hi _)
  rw [hl,show g = offDiagPermN _ σ f from Subtype.ext (SchwartzMap.ext hg),A.hPerm_mix]

lemma parity_join (P Q : ListData) :
    parity θ (mcPairChan P Q) = parity θ P.2.1 * parity θ Q.2.1 := by
  have h : (∏ k : Fin P.1, θ (P.2.1 k.rev)) = ∏ k, θ (P.2.1 k) :=
    Equiv.prod_comp Fin.revPerm (θ ∘ P.2.1)
  simp only [parity,Fin.prod_univ_add,mcPairChan,Fin.append_left,Fin.append_right,h,
    Complex.ofReal_mul]

lemma pair_val (P Q : ListData) :
    mcPairVal M θ P Q = parity θ P.2.1 * M _ (mcPairChan P Q) (tested P Q) := by
  have h : (∏ k : Fin P.1, θ (P.2.1 k.rev)) = ∏ k, θ (P.2.1 k) :=
    Equiv.prod_comp Fin.revPerm (θ ∘ P.2.1)
  rw [mcPairVal,h]
  rfl

include A

theorem native_projection (P Q : ListData) :
    mcPairVal (project M θ) θ P Q = (mcPairVal M θ P Q + mcPairVal M θ Q P)/2 := by
  have e := exchange A _ _ _ _ _ (swap_label P Q) (swap_test P Q)
  rw [pair_val,project_apply,parity_join,pair_val,pair_val,e,mul_div_assoc',mul_add,
    ← mul_assoc,← mul_assoc,parity_sq A,one_mul]

theorem same_kernel : mcKern (project M θ) θ = mcKern M θ := by
  funext P Q
  rw [mcKern,mcKern,native_projection A,native_projection A]
  simp only [Complex.div_ofNat_re,Complex.add_re]
  ring

theorem forms : mcForm (project M θ) θ = mcForm M θ := by
  unfold mcForm
  rw [same_kernel A]

theorem projected_pair (P Q : ListData) :
    mcPairVal (project M θ) θ P Q = (mcKern M θ P Q : ℂ) := by
  have h (P Q : ListData) : ((mcPairVal M θ P Q).re : ℂ) = mcPairVal M θ P Q :=
    Complex.ext rfl (mcPairVal_im_eq_zero_of_real A.hReal_mix _ _).symm
  rw [native_projection A,mcKern,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat,h,h]

theorem inner (P Q : ListData) :
    ⟪mcChainVec A.hmc_os P,mcChainVec A.hmc_os Q⟫_ℂ = mcPairVal (project M θ) θ P Q := by
  rw [projected_pair A,mcChainVec,mcChainVec,Cx.inner_ofReal,osEmbed_inner]
  change ((mcForm M θ (Finsupp.single P 1) (Finsupp.single Q 1) : ℝ) : ℂ) = _
  rw [mcForm_single,one_mul,one_mul]

theorem positive : Reconstruction.MatrixPositive (mcPairVal (project M θ) θ) :=
  matrix_of_vectors (mcChainVec A.hmc_os) (inner A)

theorem mc : MCOffDiagOSHyp (project M θ) θ := by
  refine ⟨A.hmc_os.1,unit A,fun _ => translation A,?_,?_⟩
  · intro n a δ hd
    exact ⟨Lift.weight A.C_chan A.p_chan a δ,Lift.weight_nonneg A.p_chan A.hC_chan_ge_one a hd,
      bound A n a hd⟩
  intro n a c
  obtain ⟨b,hb,h⟩ := positive A Finset.univ a c
  simp only [Complex.star_def,← Complex.re_sum,h,Complex.ofReal_re]
  exact hb

omit A in
lemma data_ext {D D' : Aperanton.OSData (ListData →₀ ℝ)}
    (e : D.S = D'.S) (v : D.u0 = D'.u0) (t : D.shift = D'.shift) : D = D' := by
  cases D
  cases D'
  cases e
  cases v
  cases t
  rfl

theorem os_data : mcOSData (mc A) = mcOSData A.hmc_os := data_ext (forms A) rfl rfl

end AllSectors

#print axioms AllSectors.swap_test
#print axioms AllSectors.native_projection
#print axioms AllSectors.same_kernel
#print axioms AllSectors.forms

#print axioms AllSectors.projected_pair
#print axioms AllSectors.positive
#print axioms AllSectors.mc
#print axioms AllSectors.os_data

end AperantonAudit

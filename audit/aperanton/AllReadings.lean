module

public import AllCanonical

@[expose] public section

/-!
# Vacuum entries of the real kernel determine the projection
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

def observation (a : Fin n → FullChannelIdx4D) (s : Slab n) : ListData :=
  ⟨n,a,s.f,s.window.low,s.window.high,(common_radius s).choose,
    (common_radius s).choose_spec.1,s.real,(common_radius s).choose_spec.2,s.inside,
    s.window.positive,s.window.nonempty,s.window.separated⟩

include A

theorem regular (a : Fin n → FullChannelIdx4D) : Scan.Regular (coreForms (project M θ) n a) := by
  obtain ⟨X,⟨e,h,_⟩,_⟩ := CompactOS.extension_iff.mp (weak A).part
  rw [word_project A]
  refine Scan.mixture _ (fun t => ?_) _
  have he := congrArg (fun P : CompactOS.Data (rank A) => P (source A t)) e
  exact he ▸ Scan.from_basic h (source A t)

theorem vacuum_pair (a : Fin n → FullChannelIdx4D) (s : Slab n) :
    coreForms M n a (Scan.test s) = mcPairVal M θ (mcVac _) (observation a s) := by
  let P := mcVac FullChannelIdx4D
  let Q := observation a s
  let e : Fin (P.1+Q.1) ≃ Fin n := finCongr (zero_add n)
  have he (j : Fin n) : e (Fin.natAdd 0 j) = j := by
    apply Fin.ext
    change 0 + j.val = j.val
    exact zero_add _
  rw [pair_val,show parity θ (mcVac _).2.1 = 1 by
    change ((∏ i : Fin 0, θ (Fin.elim0 i) : ℝ) : ℂ) = _
    simp,one_mul]
  apply exchange A _ a e (tested P Q) (convertTest n (Scan.test s))
  · intro k
    cases k using Fin.addCases with
    | left k => exact Fin.elim0 k
    | right k =>
      erw [he,mcPairChan,Fin.append_right]
      rfl
  intro x
  rw [tested_apply,Fin.prod_univ_add]
  change s.test x = (∏ i : Fin 0, _) * (∏ i : Fin n, _)
  rw [Finset.prod_of_isEmpty,one_mul,Slab.test,CompactOS.product_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  erw [Function.comp_apply,he,testedFactors,Fin.append_right]
  rfl

theorem vacuum_read (a : Fin n → FullChannelIdx4D) (s : Slab n) :
    coreForms (project M θ) n a (Scan.test s) =
      (mcKern M θ (mcVac _) (observation a s) : ℂ) :=
  (vacuum_pair (canonical A) a s).trans (projected_pair A _ _)

def reading (M : Lift.Family) (θ : FullChannelIdx4D → ℝ) (a : Fin n → FullChannelIdx4D)
    (x : Scan.Pos n) (j k : ℕ) :=
  mcKern M θ (mcVac _) (observation a (Scan.productAt x j k).toSlab)

theorem reading_eq (a : Fin n → FullChannelIdx4D) (x : Scan.Pos n) (j k : ℕ) :
    Scan.reading x (coreForms (project M θ) n a) j k = (reading M θ a x j k : ℂ) :=
  vacuum_read A a _

variable {N : Lift.Family} {Z : Lift.ScalarPart} {η : FullChannelIdx4D → ℝ}
  (C : MCTensorSO4System Z N η)

include C

/-- The two sector decompositions, parities and actions may be unrelated. -/
theorem word_iff (a : Fin n → FullChannelIdx4D) (x : Scan.Pos n) :
    (∃ K : ℝ, ∀ j, ∃ᶠ k in atTop, Scan.direction k = j ∧
      |reading M θ a x j k - reading N η a x j k| ≤ K * Scan.width k) ↔
      project M θ n a = project N η n a := by
  have h := Scan.form_close_iff x (regular A a) (regular C a)
  simp only [reading_eq A,reading_eq C,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  rw [h]
  refine ⟨fun e => ?_,fun e => ?_⟩
  · exact LinearMap.ext fun f => congrArg (fun L : CoreForm n => L ((convertTest n).symm f)) e
  unfold coreForms
  rw [e]

theorem vacuum_iff :
    (∀ Q, mcKern M θ (mcVac _) Q = mcKern N η (mcVac _) Q) ↔
      project M θ = project N η := by
  constructor
  · intro e
    funext n a
    apply (word_iff A C a (origin n)).mp
    refine ⟨1,fun j => (Scan.returns j).mono fun k hk => ⟨hk,?_⟩⟩
    rw [reading,reading,e,sub_self,abs_zero,one_mul]
    exact (Scan.width_pos k).le
  intro e Q
  apply Complex.ofReal_injective
  rw [← projected_pair A,← projected_pair C,pair_val,pair_val,e]
  have h (t : FullChannelIdx4D → ℝ) : parity t (mcVac _).2.1 = 1 := by
    change ((∏ i : Fin 0, t (Fin.elim0 i) : ℝ) : ℂ) = _
    simp
  rw [h,h]

end AllSectors

#print axioms AllSectors.regular
#print axioms AllSectors.vacuum_pair
#print axioms AllSectors.vacuum_read

#print axioms AllSectors.word_iff
#print axioms AllSectors.vacuum_iff

end AperantonAudit

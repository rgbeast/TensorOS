module

public import LiftRotation

@[expose] public section

/-!
# Exact range of the four-sector restriction of the external hypotheses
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
open TensorWightman.QFT.Scalar.TimeFirst (Mat)
namespace Lift

def scalarPart (N : Family) : ScalarPart := fun n => N n (fun _ => embedTag4D .scalar0pp)

theorem bare_system {Y : Data} (h : Common Y) (hp : RealPart Y) :
    Nonempty (MCTensorSO4System (scalarPart (fill Y)) (fill Y) theta) := by
  obtain ⟨C,p,hc,hg⟩ := estimate h
  refine ⟨{
    hmc_os := off_diag hp h
    hθ_tag := fun _ => rfl
    hθ_dichot := dichotomy
    hScalar_eq := fun _ => rfl
    hReal_mix := fun _ => fill_real h
    hPerm_mix := fun _ => fill_perm h
    C_chan := C
    hC_chan_ge_one := hc
    p_chan := p
    hShell_growth := hg
    SectorIdx := Named
    secDim := dim
    basisChan := basis
    secScalar := scalar
    idxScalar := zeroSlot
    hSecScalar_dim := scalar_one
    hBasis_scalar := basis_enc scalar Fin.elim0
    secPseudo := none
    idxPseudo := pseudoSlot
    hSecPseudo_dim := pseudo_one
    hBasis_pseudo := basis_enc none Fin.elim0
    secStress := stress
    equivStress := e2
    hBasis_stress := fun v => basis_enc stress ((finTwoArrowEquiv (Fin 4)).symm v)
    secCurv := curvature
    equivCurv := e4
    hBasis_curv := fun v => basis_enc curvature (four.symm v)
    toBasis := expand
    hToBasis_basis := singleton
    hToBasis_theta := fun a u hu => congrArg theta (only a u hu)
    hToBasis_schwinger := fun _ => expansion Y
    D_so4 := D
    hD_one := D_one
    hD_mul := D_mul
    hD_cont := D_cont
    hD_scalar := fun R => D_empty scalar rfl R _ _
    hD_pseudo := fun R => D_empty none rfl R _ _
    hD_rot01_theta := planar
    hD_so3_theta := spatial
    M_cso4 := W
    hM_holo_rot01 := W_holo
    hM_scalar := fun g => W_empty scalar rfl g _ _
    hM_pseudo := fun g => W_empty none rfl g _ _
    hM_stress := W_stress
    hM_curv := W_curv
    hM_embedSO4 := embedding
    hSchwinger_so4_basis := fun _ => fill_rotation h }⟩

theorem real_part {Y : Data} (hp : CompactOS.Positive (spread Y)) : RealPart Y := by
  intro n a c
  obtain ⟨b,hb,e⟩ := hp Finset.univ a c
  simp only [← Complex.re_sum,e,Complex.ofReal_re]
  exact hb

theorem system {Y : Data} (h : Conditions Y) :
    Nonempty (MCTensorSO4System (scalarPart (fill Y)) (fill Y) theta) :=
  bare_system h.toCommon (real_part h.positive)

/-- No representation, matrix, or extension data are required as input.
The canonical witness makes every extra channel zero. -/
theorem realized_iff (Y : Data) : Realized Y ↔ Conditions Y :=
  ⟨necessary,fun h => ⟨_,_,_,system h,fill_time h,fill_left Y⟩⟩

theorem compact_axioms {Y : Data} (h : Conditions Y) :
    CompactOS.Axioms (spread Y) := by
  obtain ⟨B⟩ := system h
  simpa only [fill_named] using named_axioms B (fill_time h)

include A in
lemma scaled_pair (a b : CompactOS.Chain namedRank) :
    gram (namedInput M) a b = amp a.labels * amp b.labels *
      mcPairVal M θ (toChain select a) (toChain select b) := by
  rw [CompactOS.gram,named_apply,amp_join]
  by_cases ha : amp a.labels = 0
  · simp [ha]
  rw [mcPairVal,named_parity A a ha,same_word,same_pair]
  rw [mul_left_comm]
  rfl

include A in
theorem positive_real_part : RealPart (extract M) := by
  intro n a c
  let d i := c i * amp (a i).labels
  have h := A.hmc_os.2.2.2.2 (fun i => toChain select (a i)) d
  rw [spread_extract]
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [scaled_pair A]
  change (conj (d i) * d j * _).re = _
  simp only [d,map_mul,amp_real]
  congr 1
  ring

theorem bare_iff (Y : Data) : Bare Y ↔ Common Y ∧ RealPart Y := by
  constructor
  · rintro ⟨s,N,t,⟨B⟩,rfl⟩
    exact ⟨common B,positive_real_part B⟩
  rintro ⟨h,hp⟩
  exact ⟨_,_,_,bare_system h hp,fill_left Y⟩

end Lift

#print axioms Lift.bare_system
#print axioms Lift.system
#print axioms Lift.realized_iff
#print axioms Lift.compact_axioms

#print axioms Lift.positive_real_part
#print axioms Lift.bare_iff

end AperantonAudit

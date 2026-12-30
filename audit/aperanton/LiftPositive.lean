module

public import LiftEuclidean

@[expose] public section

/-!
# Positivity on arbitrary native lists by deleting zero channels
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

abbrev ListIn := MCPChain FullChannelIdx4D

theorem parity_select (i : Index namedRank) (hc : coeff i ≠ 0) :
    (theta (select i) : ℂ) = ∏ l, signIndex (i.2 l) := by
  rcases i with ⟨_|s,u⟩
  · have hu : Orientation.volume u ≠ 0 := fun e => hc (by simp [coeff,e])
    rw [Orientation.time_sign hu]
    change ((-1 : ℝ) : ℂ) = _
    simp
  have eq (a : Label) : theta (embedTag4D a) = tagThetaSign4D a := rfl
  cases s with
  | scalar => simp [select,channel,eq,tagThetaSign4D,namedRank,rank]
  | stress =>
    change Fin 2 → Fin 4 at u
    simp [select,channel,eq,tagThetaSign4D,namedRank,rank,signIndex,
      Fin.prod_univ_two,apply_ite Complex.ofReal]
  | curvature =>
    change Fin 4 → Fin 4 at u
    simp [select,channel,eq,tagThetaSign4D,namedRank,rank,signIndex,
      Fin.prod_univ_four,apply_ite Complex.ofReal]

lemma pair_named (Y : Data) (a b : CompactOS.Chain namedRank)
    (ha : amp a.labels = 1) (hb : amp b.labels = 1) :
    mcPairVal (fill Y) theta (toChain select a) (toChain select b) = gram (spread Y) a b := by
  have ht : ((∏ i : Fin (toChain select a).1,
      theta ((toChain select a).2.1 (Fin.rev i)) : ℝ) : ℂ) = TensorOS.parity a.labels := by
    change ((∏ i : Fin a.size, theta (select (a.labels (Fin.rev i))) : ℝ) : ℂ) = _
    rw [show (∏ i : Fin a.size, theta (select (a.labels (Fin.rev i)))) =
      ∏ i, theta (select (a.labels i)) from
        Equiv.prod_comp Fin.revPerm (fun i => theta (select (a.labels i))),Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => parity_select _ ?_
    exact Finset.prod_ne_zero_iff.mp (show amp a.labels ≠ 0 by rw [ha]; exact one_ne_zero) i
      (Finset.mem_univ i)
  rw [← fill_named,CompactOS.gram,named_apply,amp_join,ha,hb,one_mul,one_mul]
  rw [mcPairVal,ht,same_word,same_pair]
  rfl

lemma read_list (a : ListIn) : ∃ b : CompactOS.Chain namedRank,
    amp b.labels = 1 ∧ (Kept a.2.1 → toChain select b = a) := by
  obtain ⟨b,hb,e⟩ := native_read ⟨a.1,forget ∘ a.2.1,a.2.2⟩
  refine ⟨b,hb,fun h => e.trans ?_⟩
  have ha : embedTag4D ∘ (forget ∘ a.2.1) = a.2.1 := funext h
  unfold nativeChain
  dsimp only
  rw [ha]

lemma kept_pair {a b : ListIn} (h : Kept (mcPairChan a b)) : Kept a.2.1 ∧ Kept b.2.1 := by
  constructor
  · intro k
    simpa [mcPairChan] using h (Fin.castAdd b.1 (Fin.rev k))
  · intro k
    simpa [mcPairChan] using h (Fin.natAdd a.1 k)


variable {Y : Data} (hp : RealPart Y)

include hp

theorem on_lists (C : Fin n → ListIn) (c : Fin n → ℂ) :
    0 ≤ ∑ i, ∑ j, (star (c i) * c j * mcPairVal (fill Y) theta (C i) (C j)).re := by
  classical
  choose a ha ea using fun i => read_list (C i)
  let d i := if Kept (C i).2.1 then c i else 0
  have term (i j : Fin n) :
      star (c i) * c j * mcPairVal (fill Y) theta (C i) (C j) =
        conj (d i) * d j * gram (spread Y) (a i) (a j) := by
    by_cases hk : Kept (C i).2.1 ∧ Kept (C j).2.1
    · have he := pair_named Y (a i) (a j) (ha i) (ha j)
      rw [ea i hk.1,ea j hk.2] at he
      simp [he,d,hk.1,hk.2]
    have hz : ¬ Kept (mcPairChan (C i) (C j)) := fun h => hk (kept_pair h)
    by_cases hi : Kept (C i).2.1
    · have hj : ¬ Kept (C j).2.1 := fun h => hk ⟨hi,h⟩
      simp [mcPairVal,fill_zero Y hz,d,hj]
    simp [mcPairVal,fill_zero Y hz,d,hi]
  simp only [term]
  exact hp a d

theorem off_diag (h : Common Y) : MCOffDiagOSHyp (fill Y) theta := by
  refine ⟨signs,fill_unit h,fun _ => fill_shift h,?_,fun C c => on_lists hp C c⟩
  intro n i δ hd
  obtain ⟨C,p,hc,he⟩ := estimate h
  exact ⟨weight C p i δ,weight_nonneg p hc i hd,he n i hd⟩

end Lift

#print axioms Lift.parity_select
#print axioms Lift.pair_named
#print axioms Lift.on_lists
#print axioms Lift.off_diag

end AperantonAudit

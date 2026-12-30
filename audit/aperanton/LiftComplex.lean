module

public import LiftSkew

@[expose] public section

/-!
# Clustered Cartesian data with the same shell bound and complex Euclidean values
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

open TensorWightman.QFT.ComponentData (WightmanAxioms)

lemma mult_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (i : Fin n → Index namedRank) : ‖mult z i‖ ≤ 1 := by
  rw [mult,norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
  rw [polar,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (coeff_bound _)).trans
  cases tagOf (i k) <;> simp [atom,hz]

theorem model_axioms (p : ℕ) {z : ℂ} (he : -conj z = z) (hz : ‖z‖ ≤ 1) :
    CompactOS.Axioms (spread (model p z)) := by
  refine ⟨model_unit p z,model_euclidean p z,model_positive p he,?_⟩
  intro _ _
  obtain ⟨D,q,e,hD,h⟩ := (base_axioms p).growth Set.univ (Set.finite_univ)
  refine ⟨D,q,e,hD,?_⟩
  intro n hn i _ δ R hd hu hr f hs
  rw [model_read,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mult_bound hz i)).trans ?_
  exact h hn (fun _ => Scalar.label) (fun _ => Set.mem_univ _) hd hu hr f hs

lemma down_empty : down (CompactOS.empty namedRank) = CompactOS.empty Scalar.rank := by
  have h : (fun _ : Fin 0 => Scalar.label) = Fin.elim0 := Subsingleton.elim _ _
  unfold down CompactOS.empty
  dsimp only
  rw [h]

lemma signal_model (p : ℕ) {z : ℂ} (he : -conj z = z) (s : ℝ) (a : Track) :
    signal (spread (model p z)) s a =
      ‖mult z a.labels‖^2 * signal (CompactOS.restrict (Gaussian.hierarchy p)) s (down a) := by
  have e : mult z (CompactOS.empty namedRank).labels = 1 := by
    unfold mult CompactOS.empty
    exact Finset.prod_of_isEmpty _
  have c : conj (mult z a.labels) * mult z a.labels = ↑(‖mult z a.labels‖^2) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  let h := le_max_right s (0:ℝ)
  have hl : down (a.later h) = (down a).later h := rfl
  simp only [signal,model_gram,he,e,down_empty,hl,map_one,one_mul,map_mul]
  change (conj (mult z a.labels) * mult z a.labels * _ -
    conj (mult z a.labels) * _ * (mult z a.labels * _)).re = _
  rw [← Complex.re_ofReal_mul,← c]
  congr 1
  ring

lemma small_model (p : ℕ) {z : ℂ} (he : -conj z = z) (hz : ‖z‖ ≤ 1) :
    SlabSmall (spread (model p z)) 1 := by
  intro a j
  obtain ⟨k,hk⟩ := (small_iff (Gaussian.euclidean p).basic one_pos).mpr
    (Gaussian.euclidean p).cluster (down a) j
  refine ⟨k,?_⟩
  rw [signal_model p he]
  by_cases h0 : 0 ≤ signal (CompactOS.restrict (Gaussian.hierarchy p)) (k*1) (down a)
  · exact lt_of_le_of_lt (mul_le_of_le_one_left h0
      (pow_le_one₀ (norm_nonneg _) (mult_bound hz _))) hk
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge h0)) (by positivity)

def up (a : CompactOS.Chain Scalar.rank) : Track :=
  ⟨a.size,fun _ => readTag .scalar0pp,a.slab⟩

lemma down_up (a : CompactOS.Chain Scalar.rank) : down (up a) = a := by
  rcases a with ⟨n,i,s⟩
  have hi : (fun _ : Fin n => Scalar.label) = i := funext fun _ => (Scalar.unique_label _).symm
  exact congrArg (fun j => CompactOS.Chain.mk n j s) hi

theorem model_gap {p : ℕ} (hp : 0 < p) {z : ℂ} (he : -conj z = z) {μ : ℝ} (hm : 0 < μ) :
    ¬ SlabGap (spread (model p z)) 1 μ := by
  intro h
  obtain ⟨B,⟨b,w,_⟩,_⟩ := Gaussian.wightman p
  apply Gaussian.gapless hp b w hm
  apply (CompactOS.energy_iff b w one_pos _).mpr
  intro a
  have hi : mult z (up a).labels = 1 := by
    simp [up,mult,polar,tagOf,readTag,atom,coeff]
  simpa only [signal_model p he,hi,norm_one,one_pow,one_mul,down_up] using! h (up a)

theorem imaginary_excluded (p : ℕ) : ¬ Bare (model p Complex.I) := by
  intro h
  have e := common_phase ((bare_iff _).mp h).1
  have hi := congrArg Complex.im e
  simp at hi
  norm_num at hi

theorem model_reconstruction {p : ℕ} (hp : 0 < p) {z : ℂ} (he : -conj z = z) (hz : ‖z‖ ≤ 1) :
    ∃! X : Distributions namedRank,
      @Eq (CompactOS.Data namedRank) (CompactOS.restrict X) (spread (model p z)) ∧
      Euclidean X ∧ OriginalGrowth X ∧ (ChannelShell X ↔ p ≤ 8) ∧
      ∃! B : Kernels namedRank, FullBoundary X B ∧ OutputGrowth B ∧
        ∃ w : WightmanAxioms B, ∀ μ : ℝ, 0 < μ → ¬ EnergyGap w μ := by
  obtain ⟨X,⟨e,h,g⟩,_⟩ := CompactOS.extension_iff.mp (model_axioms p he hz)
  have hs := small_model p he hz
  rw [← e,small_iff h one_pos] at hs
  have H := h.with_cluster hs
  obtain ⟨B,⟨b,w,t⟩,_⟩ := tensor_os_original H g
  refine ⟨X,⟨e,H,g,?_,B,⟨b,t,w,?_⟩,fun _ hh => hh.1.unique b⟩,fun _ hh =>
    CompactOS.restrict_injective (hh.1.trans e.symm)⟩
  · rw [← Shell.core_iff]
    have hg : (fun _ => CompactOS.restrict X) = (fun _ => spread (model p z)) :=
      congrArg (fun F : CompactOS.Data namedRank => (fun n => @F n)) e
    rw [hg,spread_channels,channels_iff p z hz]
  intro μ hm
  rw [CompactOS.energy_iff b w one_pos μ,e]
  exact model_gap hp he hm

theorem same_shell_separation {p : ℕ} (hp : 0 < p) (hu : p ≤ 8) :
    ¬ Bare (model p Complex.I) ∧
    ∃ X : Distributions namedRank,
      @Eq (CompactOS.Data namedRank) (CompactOS.restrict X) (spread (model p Complex.I)) ∧
      Euclidean X ∧ OriginalGrowth X ∧ ChannelShell X ∧
      ∃ B : Kernels namedRank, FullBoundary X B ∧ OutputGrowth B ∧
        ∃ w : WightmanAxioms B, ∀ μ : ℝ, 0 < μ → ¬ EnergyGap w μ := by
  obtain ⟨X,⟨e,h,g,c,B,v,_⟩,_⟩ := model_reconstruction hp (z := Complex.I) (by simp) (by simp)
  exact ⟨imaginary_excluded p,X,e,h,g,c.mpr hu,B,v⟩

end Lift

#print axioms Lift.model_axioms
#print axioms Lift.signal_model
#print axioms Lift.small_model
#print axioms Lift.model_gap
#print axioms Lift.imaginary_excluded

#print axioms Lift.model_reconstruction
#print axioms Lift.same_shell_separation

end AperantonAudit

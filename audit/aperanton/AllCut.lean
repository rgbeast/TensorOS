module

public import AllUniqueness

@[expose] public section

/-!
# Moving the first slab across the time-zero plane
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

open JointVacuum (translateTest changeVariables)
open TensorWightman.QFT.Scalar.TimeFirst (Point)

structure Cut (s : Slab (n+1)) where
  t : ℝ
  lower : s.window.high 0 < t
  upper : ∀ k : Fin n, t < s.window.low k.succ

theorem cut_exists (s : Slab (n+1)) : Nonempty (Cut s) := by
  cases n with
  | zero => exact ⟨s.window.high 0 + 1,lt_add_one _,fun k => Fin.elim0 k⟩
  | succ n =>
    obtain ⟨t,h,h'⟩ := exists_between (s.window.separated 0 (0 : Fin (n+1)).succ (by simp))
    refine ⟨t,h,fun k => ?_⟩
    by_cases e : k = 0
    · subst k; exact h'
    exact h'.trans_le ((s.window.nonempty _).trans
      (s.window.separated _ k.succ (Fin.succ_lt_succ_iff.mpr (Fin.pos_of_ne_zero e))).le)

namespace Cut
variable {s : Slab (n+1)} (b : Cut s)

def one : Slab 1 where
  window := {
    low _ := b.t - s.window.high 0
    high _ := b.t - s.window.low 0
    positive _ := sub_pos.mpr b.lower
    nonempty _ := sub_le_sub_left (s.window.nonempty _) _
    separated i j hij := by omega }
  f _ := changeVariables TensorOS.reflect (translateTest (-time b.t) (s.f 0))
  compact _ :=
    ((s.compact 0).comp_homeomorph (Homeomorph.subRight (-time b.t))).comp_homeomorph
      TensorOS.reflect.toHomeomorph
  real _ v := s.real 0 (TensorOS.reflect v - -time b.t)
  inside := by
    intro _ v he
    have h := s.inside 0 (TensorOS.reflect v - -time b.t) he
    have hh : (TensorOS.reflect v - -time b.t) 0 = -(v 0) + b.t := by
      simp [TensorOS.reflect,time_time]
    rw [hh] at h
    change b.t - s.window.high 0 ≤ v 0 ∧ v 0 ≤ b.t - s.window.low 0
    constructor <;> linarith

def rest : Slab n where
  window := {
    low k := s.window.low k.succ - b.t
    high k := s.window.high k.succ - b.t
    positive k := sub_pos.mpr (b.upper k)
    nonempty k := sub_le_sub_right (s.window.nonempty _) _
    separated i j hij := sub_lt_sub_right
      (s.window.separated _ _ (Fin.succ_lt_succ_iff.mpr hij)) _ }
  f k := translateTest (-time b.t) (s.f k.succ)
  compact k := (s.compact k.succ).comp_homeomorph (Homeomorph.subRight (-time b.t))
  real k v := s.real k.succ (v - -time b.t)
  inside := by
    intro k v he
    have h := s.inside k.succ (v - -time b.t) he
    rw [sub_neg_eq_add,Pi.add_apply,time_time] at h
    exact ⟨sub_le_iff_le_add.mpr h.1,le_sub_iff_add_le.mpr h.2⟩

variable (a : Fin (n+1) → FullChannelIdx4D)
def left : ListData := observation (fun _ => a 0) b.one
def right : ListData := observation (Fin.tail a) b.rest

abbrev order : Fin (1+n) ≃ Fin (n+1) := finCongr (Nat.add_comm 1 n)

lemma order_zero (k : Fin 1) : order (Fin.castAdd n k) = 0 := by
  apply Fin.ext
  change k.val = 0
  omega

lemma order_succ (k : Fin n) : order (Fin.natAdd 1 k) = k.succ := by
  apply Fin.ext
  change 1 + k.val = k.val + 1
  omega

theorem position (k : Fin (1+n)) : a (order k) = mcPairChan (b.left a) (b.right a) k := by
  cases k using Fin.addCases with
  | left i =>
    erw [order_zero,mcPairChan,Fin.append_left]
    rfl
  | right j =>
    erw [order_succ,mcPairChan,Fin.append_right]
    rfl

theorem factor (x : Events (n+1)) (k : Fin (1+n)) :
    testedFactors (b.left a) (b.right a) k (x (order k)) =
      s.f (order k) (x (order k) - -time b.t) := by
  cases k using Fin.addCases with
  | left i =>
    erw [order_zero,testedFactors,Fin.append_left,reflFn_apply,same_reflection]
    change s.f 0 (TensorOS.reflect (TensorOS.reflect (x 0)) - -time b.t) = _
    rw [reflect_twice]
  | right j =>
    erw [order_succ,testedFactors,Fin.append_right]
    rfl

theorem transport (x : Events (n+1)) :
    (offDiagShiftN _ (-time b.t) (convertTest _ (Scan.test s))).val x =
      (tested (b.left a) (b.right a)).val (x ∘ order) := by
  change s.test (x - (fun _ => -time b.t)) = _
  rw [Slab.test,CompactOS.product_apply,← Equiv.prod_comp (@order n),tested_apply]
  exact Finset.prod_congr rfl fun k _ => (b.factor a x k).symm

include A in
theorem read :
    mcPairVal M θ (b.left a) (b.right a) = (θ (a 0) : ℂ) * coreForms M _ a (Scan.test s) := by
  have h := exchange A _ _ _ _ _ (b.position a) (b.transport a)
  have hp : parity θ (b.left a).2.1 = (θ (a 0) : ℂ) := by
    change ((∏ _ : Fin 1, θ (a 0) : ℝ) : ℂ) = _
    simp
  erw [pair_val,hp,← h,A.hmc_os.2.2.1]
  rfl

end Cut

end AllSectors

#print axioms AllSectors.cut_exists
#print axioms AllSectors.Cut.position
#print axioms AllSectors.Cut.transport
#print axioms AllSectors.Cut.read

end AperantonAudit

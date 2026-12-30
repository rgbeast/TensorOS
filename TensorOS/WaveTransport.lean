module

public import TensorOS.RotationCost

@[expose] public section

/-!
# Testing a Schwinger distribution against a localized plane wave
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace TensorOS
namespace Local
open TensorOS.Oscillation
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {T : Set Tag} {p : ℕ} {x : Events n} {ξ : Phase n}

def Wave (hw : 0 < w) (x : Events n) (ξ : Phase n) (f : ZeroTest n) : Prop :=
  ∀ z, f.val z = Complex.exp (ξ z) * (Shape.basic hw).probe x z

namespace Wave
variable {hw : 0 < w} {f : ZeroTest n} (hf : Wave hw x ξ f)
include hf

lemma support : tsupport ⇑f.val ⊆ tsupport ((Shape.basic hw).probe x) := by
  rw [show ⇑f.val = (fun z => Complex.exp (ξ z)) * (Shape.basic hw).probe x from funext hf]
  exact tsupport_mul_subset_right

lemma compact : HasCompactSupport ⇑f.val :=
  ((Shape.basic hw).probe_compact hw x).of_isClosed_subset (isClosed_tsupport _) hf.support

lemma injective (hx : Patch x w R) : ∀ z ∈ tsupport ⇑f.val, Injective z :=
  fun _ hz => chronological_injective (hx.ordered _ (hf.support hz))

lemma transformed (hx : Patch x w R) (hξ : Oscillation.Pure ξ) (hu : Rotation U) (v : Point) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z, (push hu v f hf.compact (hf.injective hx)).val z =
      c * (Complex.exp (ξ.comp (pull U n) z) * (Shape.rotated hw hu).probe (move U v x) z) := by
  let a : Events n := fun _ => v
  refine ⟨Complex.exp (ξ (-(pull U n a))),modulus hξ _,fun z => ?_⟩
  obtain ⟨y,rfl⟩ := (motion hu v n).surjective z
  change (push hu v f hf.compact (hf.injective hx)).val (move U v y) = _
  rw [push_apply,hf,← mul_assoc,← Complex.exp_add,ContinuousLinearMap.comp_apply,← map_add]
  have hs : -(pull U n a) + pull U n (move U v y) = y := by
    funext i
    change -(Uᵀ *ᵥ v) + Uᵀ *ᵥ (U *ᵥ y i + v) = y i
    rw [mulVec_add,mulVec_mulVec,hu.1,one_mulVec]; abel
  rw [show motion hu v n y = move U v y from rfl,hs]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [Shape.basic,Shape.rotated,move,← mulVec_sub,mulVec_mulVec,hu.1]

end Wave

lemma pull_norm (hu : Rotation U) (ξ : Phase n) : ‖ξ.comp (pull U n)‖ ≤ 4*‖ξ‖ := by
  rw [mul_comm]
  exact (ξ.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    ((pull U n).opNorm_le_bound (by positivity) (pull_bound hu)) (norm_nonneg _))

theorem rotated_cut {x : Events (k+m)} (hx : Patch x w R)
    (g : WindowGrowth S (components r T) (2*(k+m)) s α β γ) (unit : Normalized S)
    (et : E1 S) (e : E2 S) (hp : ∀ t ∈ T, r t ≤ p)
    (hm : 0 < m) (hM : 0 < M) (hd : 0 < d) (ht : M*d < 2*w)
    (i : Fin (k+m) → Index r) (hi : ∀ j, i j ∈ components r T)
    {ξ : Phase (k+m)} (hξ : Oscillation.Pure ξ)
    (j : Fin 4) {f : ZeroTest (k+m)} (hf : Wave hx.width x ξ f) :
    ‖S i f‖ * (1+‖ξ (View.suffix (k+m) k (View.ray (View.turn (slope w R) j)))‖)^M ≤
      (4^p)^(k+m) * raw α β γ w R (4*‖ξ‖) d s (k+m) M := by
  let U := View.turn (slope w R) j
  have hu : Rotation U := View.proper _ _
  obtain ⟨v,ha,hb⟩ := hx.prepare hm j
  obtain ⟨c,hc,he⟩ := hf.transformed hx hξ hu v
  refine et.transfer i hi hp hu v f hf.compact (hf.injective hx) (by positivity)
    (raw_nonneg hx.width hx.large (by positivity) hd) ?_
  intro i' hi'
  rw [← pull_last U k m]
  exact (Shape.rotated hx.width hu).cut_bound hx.width hx.large g unit et.translation e
    (by omega) hM hd ht ha hb i' hi' (ξ := ξ.comp (pull U _))
    (fun y => hξ (pull U _ y)) (pull_norm hu ξ) (push hu v f hf.compact (hf.injective hx)) c hc he

end Local

end TensorOS

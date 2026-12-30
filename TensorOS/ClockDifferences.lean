module

public import TensorOS.SiteContinuity

@[expose] public section

/-!
# A real schedule is determined by its successive increments up to translation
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
namespace Chronos
open Gaps Sites
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {A : Schwinger r} {a b : Word r}
variable {δ ε : ℝ} {i : Fin (n+1) → Index r}

def inc {D : Type} [Sub D] (z : Fin (n+1) → D) (j : Fin n) := z j.succ - z j.castSucc

lemma inc_stamp (δ : ℝ) (t : Fin n → ℝ) (j : Fin n) :
    inc ((Gaps.all n).stamp δ t) j = t j + 2*δ := by
  have he : (Gaps.all n).extra t (j.val+1) - (Gaps.all n).extra t j.val = t j := by
    rw [Marks.extra,Marks.extra,← Finset.sum_sub_distrib,Finset.sum_eq_single j]
    · simp [Gaps.all]
    · intro l _ hl
      have he : (Gaps.all n).pos l = l.val+1 := rfl
      split_ifs <;> first | exact sub_self _ | omega
    · simp
  simp only [inc,Marks.stamp,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  linarith

lemma shift_of_inc {u v : Fin (n+1) → ℝ} (h : inc u = inc v) :
    ∃ c : ℝ, ∀ j, u j = v j+c := by
  refine ⟨u 0-v 0,?_⟩
  intro j
  induction j using Fin.induction with
  | zero => ring
  | succ j ih =>
    have he : u j.succ - u j.castSucc = v j.succ - v j.castSucc := congrFun h j
    linarith

theorem scheduled_eq (H : OrderedDensity S A) (et : E1a S)
    (i : Fin (n+1) → Index r) (x : Events (n+1)) (hd : 0 < δ)
    {t : Fin n → ℝ} (ht : Newton.positive t) {u : Fin (n+1) → ℝ}
    (he : ∀ j, inc u j = t j + 2*δ) :
    scheduled A i x (Gaps.all n) δ t = A i (config x u) := by
  have hh : inc u = inc ((Gaps.all n).stamp δ t) := funext fun j =>
    (he j).trans (inc_stamp _ _ _).symm
  obtain ⟨c,hc⟩ := shift_of_inc hh
  have hu : config x u = config x ((Gaps.all n).stamp δ t) + fun _ => time c := by
    funext j
    simp only [config,Pi.add_apply,hc,time_add,add_assoc]
  rw [hu,H.translate et i (Sites.positive hd x ((Gaps.all n).safe hd ht)).1]
  rfl

def offset (δ : ℝ) (z : Fin n → ℂ) := fun j => z j - ((2*δ:ℝ):ℂ)

lemma offset_cont (δ : ℝ) : Differentiable ℂ (@offset n δ) :=
  differentiable_pi.mpr fun j => (differentiable_apply j).sub_const _

lemma offset_inside {z : Fin n → ℂ} : offset δ z ∈ Newton.times (Fin n) ↔
    ∀ j, 2*δ < (z j).re := by
  simp only [offset,Newton.times,Set.mem_ofPred_eq,right,Complex.sub_re,Complex.ofReal_re,sub_pos]

theorem transition (H : OrderedDensity S A) (et : E1a S) (h : Branches A i (Gaps.all n))
    (x : Events (n+1)) (hd : 0 < δ) (hle : δ ≤ ε) (hu : ε ≤ 1)
    {z : Fin n → ℂ} (hz : offset ε z ∈ Newton.times (Fin n)) :
    branch A i (Gaps.all n) δ x (offset δ z) =
    branch A i (Gaps.all n) ε x (offset ε z) := by
  let c := 2*ε-2*δ
  have hc : 0 ≤ c := by unfold c;linarith
  let f (w : Fin n → ℂ) := fun j => w j + c
  have hf : Differentiable ℂ f :=
    differentiable_pi.mpr fun j => (differentiable_apply j).add_const _
  have hm : MapsTo f (Newton.times (Fin n)) (Newton.times (Fin n)) := by
    intro w hw j
    change 0 < (w j + c).re
    rw [Complex.add_re,Complex.ofReal_re]
    exact add_pos_of_pos_of_nonneg (hw j) hc
  have he : offset δ z = f (offset ε z) := by
    funext j
    simp only [offset,f,c,Complex.ofReal_sub]
    ring
  rw [he]
  refine (Newton.real_determines (Fin n)).2
    ((h.holomorphic hd (hle.trans hu) x).comp hf.differentiableOn hm)
    (h.holomorphic (hd.trans_le hle) hu x) ?_ hz
  rintro _ ⟨j,rfl⟩
  let t := Newton.sample ∘ j
  have ht : Newton.positive t := fun _ => Newton.sample_pos _
  let u := fun l => t l+c
  have hu' : Newton.positive u := fun l => add_pos_of_pos_of_nonneg (ht l) hc
  have hu₀ : f (Newton.asComplex t) = Newton.asComplex u :=
    funext fun _ => (Complex.ofReal_add _ _).symm
  change branch _ _ _ _ _ (f (Newton.asComplex t)) = branch _ _ _ _ _ (Newton.asComplex t)
  rw [hu₀,h.real hd (hle.trans hu) _ _ hu',h.real (hd.trans_le hle) hu _ _ ht]
  exact scheduled_eq H et i x hd hu' (u := (Gaps.all n).stamp ε t)
    fun l => by rw [inc_stamp];unfold u c;ring

end Chronos

end TensorOS

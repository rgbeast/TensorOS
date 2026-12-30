module

public import TensorOS.ArityCost

@[expose] public section

/-!
# Quantitative bounds in the reflection Hilbert space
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
open scoped ContDiff
open JointVacuum (join_order)
open TensorOS.Oscillation
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s m k N M : ℕ}
  {α β γ R B C D L h : ℝ}

def firstL (n m : ℕ) : Events (n+m) →L[ℝ] Events n where
  toFun := first n m
  map_add' := by intro a b; funext i; simp [first]
  map_smul' := by intro a b; funext i; simp [first]
  cont := first_cont _ _

def secondL (n m : ℕ) : Events (n+m) →L[ℝ] Events m where
  toFun := second n m
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  cont := second_cont _ _

lemma first_contract (z : Events (n+m)) : ‖first n m z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact (reflect_contract _).trans (norm_le_pi_norm _ _)

lemma second_contract (z : Events (n+m)) : ‖second n m z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm z (Fin.natAdd n i)

lemma glue_radius {x : Events n} {y : Events m} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖glue x y‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr
  intro i
  cases i using Fin.addCases with
  | left j =>
    simp only [glue,join_order,Fin.append_left,Function.comp_apply]
    exact (reflect_contract _).trans ((norm_le_pi_norm _ _).trans hx)
  | right j =>
    simp only [glue,join_order,Fin.append_right]
    exact (norm_le_pi_norm _ _).trans hy

lemma joined_all {X : Type} {A : Set X} {i : Fin n → X} {j : Fin m → X}
    (hi : ∀ a, i a ∈ A) (hj : ∀ b, j b ∈ A) :
    ∀ c, joined i j c ∈ A := by
  intro c
  cases c using Fin.addCases <;> simp [joined,join_order,hi,hj]

lemma Radius.pair {f : Test n} {g : Test m} (hf : Radius f R) (hg : Radius g R) :
    Radius (reflectedProduct f g) R := by
  intro z hz
  obtain ⟨ha,hb⟩ := reflected_support hz
  simpa only [glue_first_second] using glue_radius (hf _ ha) (hg _ hb)

lemma Cap.pair {f : Test n} {g : Test m} (hf : Cap f B D N) (hg : Cap g C L N) :
    Cap (reflectedProduct f g) (B*C) (D+L) N := by
  rw [show ⇑(reflectedProduct f g) = fun z => conj (f (first n m z)) * g (second n m z)
    from funext (reflected_apply _ _)]
  exact Cap.mul (Complex.conjCLE.contDiff.comp (f.smooth'.comp (firstL n m).contDiff))
    (g.smooth'.comp (secondL n m).contDiff)
    (hf.contract f.smooth' (firstL n m) first_contract).conjugate
    (hg.contract g.smooth' (secondL n m) second_contract)

theorem WindowGrowth.packet_bound (g : WindowGrowth S Λ (2*n) s α β γ) (unit : Normalized S)
    (hn : 0 < n) (a : Packet r) (ha : a.size ≤ n) (hi : ∀ j, a.labels j ∈ Λ)
    (radius : Radius a.test R) (cap : Cap a.test B D (2*n*s))
    (hr : 1 ≤ R) (hd : 1 ≤ D) :
    reflectionNorm S a ≤ B * cost α β γ R (2*D) s (2*n) ^ n := by
  have hB := cap.nonneg
  have hc := cost_one (show 0 < 2*n by omega) hr (show 1 ≤ 2*D by linarith) s α β γ
  have hpos := zero_le_one.trans hc
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(Complex.re_le_norm _).trans ?_⟩
  rw [reflectedForm,norm_mul,parity_norm,one_mul]
  have hf : Cap (a.pair a).val (B*B) (2*D) (2*n*s) :=
    (two_mul D).symm ▸ cap.pair cap
  have hu : Radius (a.pair a).val R := radius.pair radius
  apply (g.local_bound unit (by omega : 0 < 2*n) (by omega) (a.word a)
    (joined_all hi hi) hu hf hr (by linarith)).trans_eq
  rw [mul_pow,← pow_mul,Nat.mul_comm n 2,sq]

end TensorOS

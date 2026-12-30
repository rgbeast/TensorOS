module

public import TensorOS.Quantitative

@[expose] public section

/-!
# Arity-linear control of the real reflected diagonal

Only Euclidean values at even orders enter this bound. The word length is
n on each side of the reflecting plane. No analytic continuation enters
the definition.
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
open Gaps Local Sites
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {T : Set Tag} {R δ : ℝ} {S : Distributions r} {A : Schwinger r}

def ReflectedGrowth (S : Distributions r) : Prop :=
  ∀ T : Set Tag, T.Finite → ∃ (C : ℝ) (b : ℕ), 0 < C ∧
    ∀ {n : ℕ}, 0 < n → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ (i : Fin n → Index r), (∀ j, i j ∈ components r T) →
      ∀ x : Events n, Safe δ (fun j => x j 0) →
      ‖recovered S (joined i i) (glue x x)‖ ≤ (C * (n*size ‖x‖ δ)^b)^(n+n)

lemma reflected_patch {x : Events n} (hn : 0 < n) (hr : 0 ≤ R) (hd : 0 < δ) (hu : δ ≤ 1)
    (hx : ‖x‖ ≤ R+4*n) (hs : Safe δ (fun j => x j 0)) :
    Patch (glue x x) (δ/8) (R + 4*((n+n:ℕ):ℝ)) where
  width := by positivity
  small := by linarith
  large := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  bound i := by
    apply (norm_le_pi_norm _ i).trans ((glue_radius hx hx).trans _)
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  gaps a b hab := by
    cases a using Fin.addCases with
    | left j =>
      cases b using Fin.addCases with
      | left k =>
        simp only [glue,join_order,Fin.append_left,Function.comp_apply]
        change -(x j.rev 0) + 16*(δ/8) ≤ -(x k.rev 0)
        have hh : k.rev < j.rev := by simpa using (show j < k from hab)
        linarith [hs.2 _ _ hh]
      | right k =>
        simp only [glue,join_order,Fin.append_left,Fin.append_right,Function.comp_apply]
        change -(x j.rev 0) + 16*(δ/8) ≤ x k 0
        linarith [hs.1 j.rev,hs.1 k]
    | right j =>
      cases b using Fin.addCases with
      | left k =>
        simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd] at hab
        omega
      | right k =>
        simp only [glue,join_order,Fin.append_right]
        linarith [hs.2 j k (by simpa using hab)]

theorem OSGrowth.reflected (g : OSGrowth S) (u : Normalized S) (e : E1 S) (p : E2 S) :
    ReflectedGrowth S := by
  intro T ht
  obtain ⟨m,hm⟩ := (ht.image r).bddAbove
  obtain ⟨s,α,β,γ,hg⟩ := g T ht
  obtain ⟨C,b,hc,he⟩ := Parameters.arity.coefficient_bound
    Parameters.inverse_width Parameters.width Parameters.radius α β γ s m
  refine ⟨C*2^b,b,by positivity,?_⟩
  intro n hn δ hd hu i hi x hs
  let R := ‖x‖
  have hr : 0 ≤ R := norm_nonneg _
  have hx : ‖x‖ ≤ R + 4*n := le_add_of_nonneg_right (by positivity)
  have hj : ∀ j, joined i i j ∈ components r T := by
    intro j
    cases j using Fin.addCases <;> simp only [joined,join_order,Fin.append_left,Fin.append_right,
      Function.comp_apply,hi]
  let z : Parameters := ⟨n+n,R,δ,by omega,hr,hd,hu⟩
  have hh := (hg.window _).point_bound u e p (p := m)
    (fun t h => hm (mem_image_of_mem r h)) (by omega : 0 < n+n) (reflected_patch hn hr hd hu hx hs) hj
  apply (hh.trans (pow_le_pow_left₀ (he z).1 (he z).2 _)).trans_eq
  change (C * (((n+n:ℕ):ℝ)*size R δ)^b)^(n+n) = _
  rw [show ((n+n:ℕ):ℝ)*size R δ = 2*(n*size R δ) by push_cast; ring,
    mul_pow (2:ℝ) _ b,← mul_assoc C]

end TensorOS

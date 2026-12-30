module

public import TensorOS.Directional

@[expose] public section

/-!
# Mixed derivatives as multilinear maps and their diagonal restriction
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace SCV
open Metric NormalFamily
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {U : Set X} {f : X → ℂ} {x v : X} {R C : ℝ} {n : ℕ}

def mixed (f : X → ℂ) : (n : ℕ) → (Fin n → X) → X → ℂ :=
  Nat.rec (motive := fun n => (Fin n → X) → X → ℂ) (fun _ => f)
    (fun _ g u x => fderiv ℂ (g (Fin.tail u)) x (u 0))

lemma mixed_zero (f : X → ℂ) (u : Fin 0 → X) : mixed f 0 u = f := rfl

lemma mixed_succ (f : X → ℂ) (u : Fin (n+1) → X) (x : X) :
    mixed f (n+1) u x = fderiv ℂ (mixed f n (Fin.tail u)) x (u 0) := rfl

variable [ProperSpace X] (ho : IsOpen U) (h : DifferentiableOn ℂ f U)
include ho h

lemma mixed_diff (n : ℕ) (u : Fin n → X) : DifferentiableOn ℂ (mixed f n u) U := by
  induction n with
  | zero => exact h
  | succ n ih => exact directional ho (ih (Fin.tail u)) _

lemma mixed_add {n : ℕ} (u : Fin n → X) (i : Fin n) (a b : X) :
    EqOn (mixed f n (update u i (a+b)))
      (mixed f n (update u i a) + mixed f n (update u i b)) U := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    intro x hx
    have hn := ho.mem_nhds hx
    cases i using Fin.cases with
    | zero => simp only [Pi.add_apply,mixed_succ,Fin.tail_update_zero,update_self,map_add]
    | succ i =>
      have he := (ih (Fin.tail u) i).eventuallyEq_of_mem hn
      have hd (v : Fin n → X) := (mixed_diff ho h n v).differentiableAt hn
      simp only [Pi.add_apply,mixed_succ,Fin.tail_update_succ,update_of_ne (Fin.succ_ne_zero _).symm]
      rw [he.fderiv_eq,fderiv_add (hd _) (hd _)]
      rfl

lemma mixed_scale {n : ℕ} (u : Fin n → X) (i : Fin n) (c : ℂ) (a : X) :
    EqOn (mixed f n (update u i (c • a))) (c • mixed f n (update u i a)) U := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    intro x hx
    have hn := ho.mem_nhds hx
    cases i using Fin.cases with
    | zero => simp only [Pi.smul_apply,mixed_succ,Fin.tail_update_zero,update_self,map_smul]
    | succ i =>
      have he := (ih (Fin.tail u) i).eventuallyEq_of_mem hn
      have hd (v : Fin n → X) := (mixed_diff ho h n v).differentiableAt hn
      simp only [Pi.smul_apply,mixed_succ,Fin.tail_update_succ,update_of_ne (Fin.succ_ne_zero _).symm]
      rw [he.fderiv_eq,fderiv_const_smul (hd _)]
      rfl

omit ho h in
def differential (ho : IsOpen U) (h : DifferentiableOn ℂ f U) (hx : x ∈ U) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => X) ℂ where
  toFun u := mixed f n u x
  map_update_add' := by
    intro d u i a b
    obtain rfl := Subsingleton.elim d (instDecidableEqFin n)
    exact mixed_add ho h u i a b hx
  map_update_smul' := by
    intro d u i c a
    obtain rfl := Subsingleton.elim d (instDecidableEqFin n)
    exact mixed_scale ho h u i c a hx

lemma diagonal (x v : X) {t : ℂ} (ht : line x v t ∈ U) (n : ℕ) :
    iteratedDeriv n (f ∘ line x v) t = mixed f n (fun _ => v) (line x v t) := by
  induction n generalizing t with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    have he : iteratedDeriv n (f ∘ line x v) =ᶠ[𝓝 t] mixed f n (fun _ => v) ∘ line x v := by
      filter_upwards [(line_deriv x v t).continuousAt.eventually (ho.mem_nhds ht)] with s hs
      exact ih hs
    rw [iteratedDeriv_succ,he.deriv_eq]
    exact (((mixed_diff ho h n (fun _ => v)).differentiableAt (ho.mem_nhds ht)).hasFDerivAt.comp_hasDerivAt
      t (line_deriv x v t)).deriv

end SCV

end TensorOS

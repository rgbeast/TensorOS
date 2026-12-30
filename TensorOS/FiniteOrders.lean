module

public import TensorOS.PatchDensity

@[expose] public section

/-!
# Per-word Schwartz orders suffice for the local Fourier inversion argument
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
open Local
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {T : Set Tag} {Λ : Set (Index r)}

lemma components.finite (r : Tag → ℕ) (h : T.Finite) : (components r T).Finite := by
  classical
  let _ := h.fintype
  let f : (Σ t : T, Fin (r t.val) → Fin 4) → Index r := fun a => ⟨a.1.val,a.2⟩
  apply (Set.finite_range f).subset
  rintro ⟨t,i⟩ ht
  exact ⟨⟨⟨t,ht⟩,i⟩,rfl⟩

lemma finite_order (F : ZeroTest n →L[ℂ] ℂ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ f : ZeroTest n, ‖F f‖ ≤ C * s.sup (schwartzSeminormFamily ℝ (Events n) ℂ) f.val := by
  let W := (extension F).restrictScalars ℝ
  let p := (normSeminorm ℝ ℂ).comp W.toLinearMap
  obtain ⟨s,C,_,hc⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℝ (Events n) ℂ) p W.continuous.norm
  refine ⟨s,C,C.coe_nonneg,fun f => ?_⟩
  rw [← extension_apply F]
  exact hc f.val

/-- E0 on finitely many labels gives all the bounds used by local Fourier inversion. -/
theorem finite_window (S : Distributions r) (h : Λ.Finite) (N : ℕ) :
    ∃ s α, WindowGrowth S Λ N s α 1 0 := by
  classical
  let _ := h.fintype
  let W := Σ n : Fin (N+1), Fin n.val → Λ
  choose orders C hp hc using fun w : W => finite_order (S (Subtype.val ∘ w.2))
  let s := Finset.univ.sup fun w => (orders w).sup (fun k => max k.1 k.2)
  let α := 1 + ∑ w, C w
  have hα : 0 < α := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => hp _)
  refine ⟨s,α,hα,one_pos,?_⟩
  intro n hn hm i hi f
  let w : W := ⟨⟨n,by omega⟩,fun j => ⟨i j,hi j⟩⟩
  simp only [one_pow,mul_one,Real.rpow_zero]
  apply (hc w f).trans
  have hC : C w ≤ α := (Finset.single_le_sum (f := C) (fun _ _ => hp _) (Finset.mem_univ w)).trans
    (le_add_of_nonneg_left zero_le_one)
  apply mul_le_mul hC _ (apply_nonneg _ _) hα.le
  apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
  intro k hk
  have he : max k.1 k.2 ≤ s :=
    (Finset.le_sup (f := fun j : ℕ × ℕ => max j.1 j.2) hk).trans
      (Finset.le_sup (f := fun u => (orders u).sup (fun j => max j.1 j.2)) (Finset.mem_univ w))
  have hh : max k.1 k.2 ≤ n*s := he.trans (Nat.le_mul_of_pos_left s hm)
  exact Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ (Events n) ℂ)
    (x := f.val) (Finset.mem_Iic.mpr (max_le_iff.mp hh))

end TensorOS

module

public import TensorOS.CartesianFamily

@[expose] public section

/-!
# Exact finite recovery in each word and for arbitrary linear targets
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.Cartesian

open MeasureTheory
variable {n m : ℕ}

namespace Family
variable {I : Type} (A : Family I)

variable {V : Type} [AddCommMonoid V] [Module ℂ V]

def expand (a : A.Label) (d : DegreePair) : Index A.rank :=
  ⟨⟨a.1,a.2,d.degree,d.right⟩,d.left⟩

lemma resolution (a : A.Label) :
    ∃ (q : ℕ) (d : Fin q → DegreePair) (c : Fin q → ℝ),
      ∀ l : Fin (A.dim a.1), (∑ k, (c k : ℂ) * A.entry (A.expand a (d k)) l) =
        if l = a.2 then 1 else 0 := by
  obtain ⟨q,d,c,h⟩ := (A.action a.1).enough a.2
  refine ⟨q,d,c,fun l => ?_⟩
  simpa only [entry,expand,Complex.ofReal_sum,Complex.ofReal_mul,
    apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero] using congrArg Complex.ofReal (h l)

theorem resolve_with (a : Fin n → A.Label)
    (q : Fin n → ℕ) (d : ∀ k, Fin (q k) → DegreePair) (c : ∀ k, Fin (q k) → ℝ)
    (h : ∀ k (l : Fin (A.dim (a k).1)), (∑ j, (c k j : ℂ) *
      A.entry (A.expand (a k) (d k j)) l) = if l = (a k).2 then 1 else 0) :
    ∀ (V : Type) [AddCommMonoid V] [Module ℂ V] (F : (Fin n → A.Label) → V),
      (∑ u : ∀ k, Fin (q k), ((∏ k, c k (u k) : ℝ) : ℂ) •
        A.combine F (fun k => A.expand (a k) (d k (u k)))) = F a := by
  intro E _ _ F
  let L := (k : Fin n) → Fin (A.dim (a k).1)
  let p : L := fun k => (a k).2
  let v (l : L) := F (fun k => ⟨(a k).1,l k⟩)
  let T (u : ∀ k, Fin (q k)) := fun k => A.expand (a k) (d k (u k))
  have he (u : ∀ k, Fin (q k)) : A.combine F (T u) =
      ∑ l : L, (∏ k, A.entry (T u k) (l k)) • v l := rfl
  change (∑ u, _ • A.combine F (T u)) = _
  simp_rw [he,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  have hm (l : L) :
      (∑ u : ∀ k, Fin (q k), ((∏ k, c k (u k) : ℝ) : ℂ) *
        (∏ k, A.entry (T u k) (l k))) =
      ∏ k, if l k = p k then (1:ℂ) else 0 := by
    have hprod := Finset.prod_congr (s₁ := Finset.univ) rfl
      (fun k (_ : k ∈ Finset.univ) => h k (l k))
    rw [Fintype.prod_sum] at hprod
    simp only [Finset.prod_mul_distrib] at hprod
    simp only [Complex.ofReal_prod]
    exact hprod
  simp_rw [← Finset.sum_smul,hm]
  rw [Finset.sum_eq_single p]
  · simp
    rfl
  · intro l _ hl
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hl
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk),zero_smul]
  simp

theorem resolve (a : Fin n → A.Label) :
    ∃ (q : Fin n → ℕ) (d : ∀ k, Fin (q k) → DegreePair) (c : ∀ k, Fin (q k) → ℝ),
      ∀ (V : Type) [AddCommMonoid V] [Module ℂ V] (F : (Fin n → A.Label) → V),
      (∑ u : ∀ k, Fin (q k), ((∏ k, c k (u k) : ℝ) : ℂ) •
        A.combine F (fun k => A.expand (a k) (d k (u k)))) = F a := by
  choose q d c h using fun k => A.resolution (a k)
  refine ⟨q,d,c,?_⟩
  exact A.resolve_with a q d c h

theorem span_eq (F : (Fin n → A.Label) → V) :
    Submodule.span ℂ (Set.range (A.combine F)) = Submodule.span ℂ (Set.range F) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.sum_mem _ (fun u _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self _)))
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  obtain ⟨_,_,_,h⟩ := A.resolve a
  rw [← h V F]
  exact Submodule.sum_mem _ (fun u _ => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self _)))

theorem lift_injective {X Y : Shell.Forms A.Label}
    (h : @Eq (CompactOS.Data A.rank) (A.lift X) (A.lift Y)) : X = Y := by
  funext n a
  obtain ⟨_,_,_,e⟩ := A.resolve a
  rw [← e _ (X n),← e _ (Y n)]
  exact Finset.sum_congr rfl fun u _ => by
    rw [← A.lift_eq,← A.lift_eq]
    congr 1
    exact congrArg (fun F : CompactOS.Data A.rank => F _) h

end Family

end TensorOS.Cartesian

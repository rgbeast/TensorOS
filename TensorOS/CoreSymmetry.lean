module

public import TensorOS.CoreExtension
public import TensorOS.RotateTests

@[expose] public section

/-!
# Symmetries on the compact domain

Compare two continuous functionals after a change of variables by
extending one of them to Schwartz space. Only compact tests with
support off the diagonals are needed for the comparison.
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

namespace TensorOS.CompactOS
open MeasureTheory Separated Metric
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

variable {X : Distributions r}

structure Symmetries (P : Data r) : Prop where
  translation : ∀ {n : ℕ} (i : Fin n → Index r) (v : Point) (f g : CoreTest n),
    (∀ x, g.val x = f.val (fun k => x k + v)) → P i f = P i g
  rotation : ∀ {n : ℕ} (i : Fin n → Index r) (U : Mat), Rotation U →
    ∀ f g : CoreTest n, (∀ x, g.val x = f.val (fun k => U *ᵥ x k)) →
      (∑ b : Indices i, tensorEntry (liftMat U) i b * P (reindex i b) f) = P i g
  symmetry : ∀ {n : ℕ} (i : Fin n → Index r) (σ : Equiv.Perm (Fin n))
    (f g : CoreTest n), (∀ y, g.val y = f.val (y ∘ σ.symm)) → P (i ∘ σ) g = P i f

lemma transfer (e : Events n ≃ₜ Events n) (T : Test n →L[ℂ] Test n)
    (ht : ∀ (f : Test n) x, T f x = f (e x))
    (hi : ∀ x, Injective (e x) → Injective x)
    (L M : ZeroTest n →L[ℂ] ℂ)
    (he : ∀ f g : CoreTest n, (∀ x, g.val x = f.val (e x)) →
      L (includeTest n f) = M (includeTest n g))
    (f g : ZeroTest n) (hg : ∀ x, g.val x = f.val (e x)) :
    L f = M g := by
  let Q := (Local.extension M).comp (T.comp (zeroDiagonal n).subtypeL)
  have hq (u v : ZeroTest n) (h : ∀ x, v.val x = u.val (e x)) : Q u = M v := by
    have hu : T u.val = v.val := SchwartzMap.ext fun x => (ht _ _).trans (h x).symm
    change Local.extension M (T u.val) = _
    rw [hu,Local.extension_apply]
  have hl : L = Q := by
    apply ext
    intro u
    have hv : ⇑(T u.val) = u.val ∘ e := funext (ht _)
    let v : CoreTest n := ⟨T u.val,by
      constructor
      · rw [hv]; exact u.property.1.comp_homeomorph e
      · rw [hv]
        intro x hx
        exact hi _ (u.property.2 (tsupport_comp_subset_preimage u.val e.continuous hx))⟩
    exact (he u v (ht _)).trans (hq _ (includeTest n v) (ht _)).symm
  exact (congrArg (fun H : ZeroTest n →L[ℂ] ℂ => H f) hl).trans (hq f g hg)

theorem symmetries_iff : Symmetries (restrict X) ↔ E1 X ∧ E3 X := by
  constructor
  · intro e
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro n i v
      let a := fun _ : Fin n => v
      exact transfer (Homeomorph.addRight a) (JointVacuum.translateTest (-a))
        (fun f x => by rw [JointVacuum.translateTest_apply,sub_neg_eq_add]; rfl)
        (fun _ h j k he => h (congrArg (· + v) he)) (X i) (X i) (e.translation i v)
    · intro n i U hU f g hg
      let L : ZeroTest n →L[ℂ] ℂ :=
        ∑ b : Indices i, tensorEntry (liftMat U) i b • X (reindex i b)
      have hl (u : ZeroTest n) : L u =
          ∑ b : Indices i, tensorEntry (liftMat U) i b * X (reindex i b) u := by
        simp only [L,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
      let a := Reverse.rotateEvents hU n
      rw [← hl]
      apply transfer a.toHomeomorph (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ a)
        (fun _ _ => rfl) (fun _ h j k he => h (congrArg (fun v => U *ᵥ v) he)) L (X i)
        _ f g hg
      intro u v hv
      rw [hl]
      exact e.rotation i U hU u v hv
    · intro n i σ f g hg
      exact (transfer (rearrange σ).symm.toHomeomorph
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rearrange σ).symm)
        (fun _ _ => rfl) (fun x h => by
          have hx : Injective (x ∘ σ.symm) := h
          exact (show x ∘ σ.symm ∘ σ = x by ext k; simp) ▸ hx.comp σ.injective)
        (X i) (X (i ∘ σ)) (fun u v hv => (e.symmetry i σ u v hv).symm) f g hg).symm
  rintro ⟨e,p⟩
  exact ⟨fun i v f g => e.translation i v (includeTest _ f) (includeTest _ g),
    fun i U h f g => e.rotation i U h (includeTest _ f) (includeTest _ g),
    fun i σ f g => p i σ (includeTest _ f) (includeTest _ g)⟩

theorem unit_iff : UnitValue (restrict X) ↔ Normalized X := by
  constructor
  · intro u i f
    exact u i ⟨f.val,HasCompactSupport.of_compactSpace _,fun _ _ j => Fin.elim0 j⟩
  exact fun u i f => u i (includeTest _ f)

end TensorOS.CompactOS

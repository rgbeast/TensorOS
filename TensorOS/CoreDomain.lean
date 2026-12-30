module

public import TensorOS.ChannelShell
public import TensorOS.BasicBoundary

@[expose] public section

/-!
# The compact off-diagonal domain

A functional is initially only algebraically linear. A polynomial
bound in the separation and radius of compact supports will give a
unique continuous functional on the closed space of flat tests.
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

/-- Smooth joint tests with compact support disjoint from all diagonals. -/
def space (n : ℕ) : Submodule ℂ (Test n) where
  carrier := {f | HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ clear n}
  zero_mem' := by simp [HasCompactSupport,tsupport]
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1,(tsupport_add _ _).trans (union_subset hf.2 hg.2)⟩
  smul_mem' := by
    intro c f hf
    exact ⟨hf.1.smul_left,(tsupport_smul_subset_right (fun _ => c) _).trans hf.2⟩

abbrev CoreTest (n : ℕ) := ↥(space n)
abbrev CoreForm (n : ℕ) := CoreTest n →ₗ[ℂ] ℂ
abbrev Data (r : Tag → ℕ) := ∀ {n : ℕ}, (Fin n → Index r) → CoreForm n

def includeTest (n : ℕ) : CoreTest n →ₗ[ℂ] ZeroTest n :=
  Submodule.inclusion fun _ h => flat_off fun _ hx => h.2 hx

@[simp] lemma includeTest_val (f : CoreTest n) : (includeTest n f).val = f.val := rfl

def restrict (X : Distributions r) : Data r :=
  fun {n} i => (X i).toLinearMap.comp (includeTest n)

lemma restrict_apply (X : Distributions r) (i : Fin n → Index r) (f : CoreTest n) :
    restrict X i f = X i (includeTest n f) := rfl

/-- No growth or symmetry is needed for uniqueness. -/
lemma ext {L P : ZeroTest n →L[ℂ] ℂ}
    (e : ∀ f : CoreTest n, L (includeTest n f) = P (includeTest n f)) : L = P := by
  apply sub_eq_zero.mp
  apply vanish (U := fun _ : Unit => clear n) (fun _ => clear_open n)
    (fun _ => Subset.rfl) (fun _ h => ⟨(),h⟩)
  intro _ f hc hs
  exact sub_eq_zero.mpr (e ⟨f.val,hc,hs⟩)

theorem restrict_injective {X Y : Distributions r} (e : @Eq (Data r) (restrict X) (restrict Y)) :
    @X = @Y := by
  funext n i
  apply ext
  exact fun f => congrArg (fun P : Data r => P i f) e

/-- At a fixed arity, an arbitrary exponent and constant suffice for extension. -/
def Bound (L : CoreForm n) (C : ℝ) (N : ℕ) : Prop :=
  ∀ {δ R : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ R → ∀ f : CoreTest n,
    InShell (includeTest n f) δ R →
    ‖L f‖ ≤ C * ((1+R)/δ)^N * ∫ y, ‖f.val y‖

/-- The exponent must be linear in the arity to test OS II growth. -/
def Growth (P : Data r) : Prop :=
  ∀ T : Set Tag, T.Finite → ∃ (D : ℝ) (a b : ℕ), 0 < D ∧
    ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → Index r, (∀ j, i j ∈ components r T) →
      Bound (P i) ((D * (n:ℝ)^a)^n) (n*b)

lemma inShell_clear {f : ZeroTest n} {δ R : ℝ} (h : 0 < δ) (hs : InShell f δ R) :
    tsupport ⇑f.val ⊆ clear n := by
  intro y hy a b he
  by_contra hn
  have hb : tsupport ⇑f.val ⊆ {x | δ ≤ ‖x a - x b‖} :=
    closure_minimal (fun x hx => (hs x hx).1.pair a b hn)
      (isClosed_le continuous_const ((continuous_apply a).sub (continuous_apply b)).norm)
  have hh : δ ≤ ‖y a - y b‖ := hb hy
  rw [he,sub_self,norm_zero] at hh
  exact h.not_ge hh

theorem growth_iff {X : Distributions r} : Growth (restrict X) ↔ ShellGrowth X := by
  constructor
  · intro g T ht
    obtain ⟨D,a,b,hD,hh⟩ := g T ht
    refine ⟨D,a,b,hD,?_⟩
    intro n hn i hi δ R hδ hd hR f hc hs
    exact hh hn i hi hδ hd hR ⟨f.val,hc,inShell_clear hδ hs⟩ hs
  intro g T ht
  obtain ⟨D,a,b,hD,hh⟩ := g T ht
  refine ⟨D,a,b,hD,?_⟩
  intro n hn i hi δ R hδ hd hR f hs
  exact hh hn i hi hδ hd hR (includeTest n f) f.property.1 hs

theorem channel_growth {P : Data r} (C : Index r → ℝ) (p : Index r → ℕ)
    (hc : ∀ j, 1 ≤ C j)
    (g : ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → Index r, ∀ {δ : ℝ}, 0 < δ →
      ∀ f : CoreTest n, (∀ y, f.val y ≠ 0 → Shell.EuclideanSep y δ) →
      ‖P i f‖ ≤ (∏ j, C (i j)) * (n.factorial : ℝ)^2 *
        (1 + (δ⁻¹)^(∑ j, p (i j))) * ∫ y, ‖f.val y‖) : Growth P := by
  intro T ht
  obtain ⟨D,q,hD,hh⟩ := Shell.domination C p hc ht
  refine ⟨D,2,q,hD,?_⟩
  intro n hn i hi δ R hd hu hr f hs
  exact (g hn i hd f (fun y hy => Shell.of_spacing (hs y hy).1)).trans
    (mul_le_mul_of_nonneg_right (hh hn i hi hd hu hr) (integral_nonneg fun _ => norm_nonneg _))

theorem original_iff {X : Distributions r} (h : Basic X) :
    Growth (restrict X) ↔ OriginalGrowth X :=
  growth_iff.trans (shell_growth_iff h)

end TensorOS.CompactOS

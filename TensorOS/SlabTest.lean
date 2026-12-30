module

public import TensorOS.CoreDomain
public import TensorOS.PacketContinuity

@[expose] public section

/-!
# Real products in positive disjoint time slabs

The support and reality conditions are imposed on one-site factors.
The coefficients in a finite matrix test remain complex.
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

abbrev Site := SchwartzMap Point ℂ

structure Window (n : ℕ) where
  low : Fin n → ℝ
  high : Fin n → ℝ
  positive : ∀ i, 0 < low i
  nonempty : ∀ i, low i ≤ high i
  separated : ∀ i j, i < j → high i < low j

def Window.contains (s : Window n) (f : Fin n → Site) : Prop :=
  ∀ (i : Fin n) (v : Point), f i v ≠ 0 → s.low i ≤ v 0 ∧ v 0 ≤ s.high i

structure Slab (n : ℕ) where
  window : Window n
  f : Fin n → Site
  compact : ∀ i, HasCompactSupport ⇑(f i)
  real : ∀ i v, (f i v).im = 0
  inside : window.contains f

def product (f : Fin n → Site) : Test n :=
  (transport n).symm (JointVacuum.product fun i => JointVacuum.changeVariables front (f i))

lemma product_apply (f : Fin n → Site) (x : Events n) :
    product f x = ∏ i, f i (x i) := by
  rw [product,transport_symm_apply,JointVacuum.product_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg (f i) (front.apply_symm_apply _)

lemma product_support (f : Fin n → Site) {x : Events n}
    (hx : x ∈ tsupport ⇑(product f)) (i : Fin n) : x i ∈ tsupport ⇑(f i) := by
  apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_apply i)) hx
  intro u hu
  exact subset_closure (fun he =>
    hu ((product_apply f u).trans (Finset.prod_eq_zero (Finset.mem_univ i) he)))

lemma product_compact (f : Fin n → Site) (h : ∀ i, HasCompactSupport ⇑(f i)) :
    HasCompactSupport ⇑(product f) := by
  have hc := isCompact_pi_infinite (X := fun _ : Fin n => Point)
    (s := fun i => tsupport ⇑(f i)) (fun i => h i)
  exact hc.of_isClosed_subset (isClosed_tsupport _) fun _ hx => product_support f hx

/-- Determine a continuous joint functional on all time-first products. -/
theorem product_ext {W : Form n} (h : ∀ f, W (product f) = 0) : W = 0 := by
  have he : W.comp (transport n).symm.toContinuousLinearMap = 0 := by
    apply JointVacuum.product_ext
    intro f
    have hu := h (fun i => JointVacuum.changeVariables front.symm (f i))
    have hv : (fun i => JointVacuum.changeVariables front
        (JointVacuum.changeVariables front.symm (f i))) = f := by
      funext i
      apply SchwartzMap.ext
      intro x
      exact congrArg (f i) (front.symm_apply_apply x)
    unfold product at hu
    rw [hv] at hu
    exact hu
  apply ContinuousLinearMap.ext
  intro f
  have ht : W ((transport n).symm (transport n f)) = 0 :=
    DFunLike.congr_fun he (transport n f)
  rw [ContinuousLinearEquiv.symm_apply_apply] at ht
  exact ht

def Slab.test (a : Slab n) : Test n := product a.f

lemma Slab.support (a : Slab n) : tsupport ⇑a.test ⊆ positiveTimes n := by
  intro x hx
  have ht (i : Fin n) : a.window.low i ≤ x i 0 ∧ x i 0 ≤ a.window.high i := by
    have hc : IsClosed {u : Point | a.window.low i ≤ u 0 ∧ u 0 ≤ a.window.high i} :=
      (isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_le (continuous_apply 0) continuous_const)
    exact closure_minimal (a.inside i) hc (product_support a.f hx i)
  exact ⟨fun i j hij =>
    lt_of_le_of_lt (ht i).2 ((a.window.separated i j hij).trans_le (ht j).1),
    fun i => (a.window.positive i).trans_le (ht i).1⟩

structure Chain (r : Tag → ℕ) where
  size : ℕ
  labels : Fin size → Index r
  slab : Slab size

def Chain.packet (a : Chain r) : Packet r := ⟨a.size,a.labels,a.slab.test,a.slab.support⟩

def Chain.pair (a b : Chain r) : CoreTest (a.size+b.size) :=
  ⟨reflectedProduct a.slab.test b.slab.test,
    reflected_compact (product_compact a.slab.f a.slab.compact)
      (product_compact b.slab.f b.slab.compact),
    fun _ hx => chronological_injective (a.packet.ordered b.packet hx)⟩

def gram (P : Data r) (a b : Chain r) :=
  parity a.labels * P (joined a.labels b.labels) (a.pair b)

def Positive (P : Data r) := MatrixPositive (gram P)

theorem gram_restrict (X : Distributions r) (a b : Chain r) :
    gram (restrict X) a b = reflectedForm X a.packet b.packet := rfl

theorem positive_of_joint {X : Distributions r} (h : E2 X) : Positive (restrict X) := by
  intro α s p c
  exact h s (fun i => (p i).packet) c

end TensorOS.CompactOS

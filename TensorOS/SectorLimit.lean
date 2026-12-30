module

public import TensorOS.SlidingTests

@[expose] public section

/-!
# Distributional clustering in each escaping tilted sector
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
open MeasureTheory Separated ComponentData
open Fields (Args basis)
open JointVacuum (chamber)
namespace Reverse
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {F : AnalyticData.Family r} {x : Events n}
variable (h : SectorData r)
open JointVacuum (join_order)
variable {m : ℕ} {y : Events m} {δ : ℝ}
variable {f : ZeroTest n} {g : ZeroTest m}

def target (i : Fin n → Index r) (j : Fin m → Index r)
    (f : ZeroTest n) (g : ZeroTest m) (w : Events (n+m)) :=
  (h.point i (leftBlock n m w) * f.val (leftBlock n m w)) *
  (h.point j (rightBlock n m w) * g.val (rightBlock n m w))

lemma target_integral (i : Fin n → Index r) (j : Fin m → Index r) (f : ZeroTest n) (g : ZeroTest m) :
    ∫ w, target h i j f g w = h.S i f * h.S j g := by
  rw [h.full.pair,h.full.pair,
    ← (blocks_volume n m).integral_comp (blocks n m).measurableEmbedding]
  have hc : (fun z => target h i j f g (blocks n m z)) =
      fun z : Events n × Events m => (h.point i z.1 * f.val z.1) * (h.point j z.2 * g.val z.2) := by
    funext z
    have he := (blocks n m).symm_apply_apply z
    have hl : leftBlock n m (blocks n m z) = z.1 := congrArg Prod.fst he
    have hr : rightBlock n m (blocks n m z) = z.2 := congrArg Prod.snd he
    rw [target,hl,hr]
  rw [hc]
  exact integral_prod_mul (fun x => h.point i x * f.val x) (fun y => h.point j y * g.val y)

theorem sector_limit (i : Fin n → Index r) (j : Fin m → Index r)
    {t : ℕ → Point} (hc : ∀ k, ‖t k‖ ≤ 2*t k 0)
    (hs : Tendsto (fun k => t k 0) atTop atTop) (hd : escapes (spacePart ∘ t))
    {a : ℕ → ZeroTest (n+m)} (ha : ∀ k, Compatible f g (t k) (a k)) :
    Tendsto (fun k => h.S (Fin.append i j) (a k)) atTop
      (𝓝 (h.S i f * h.S j g)) := by
  obtain ⟨b,hb,hu⟩ := dominated h i j hc ha
  let G := fun k => integrand h i j (a k) (t k)
  have hm (k : ℕ) : AEStronglyMeasurable (G k) volume :=
    (((h.full.moderate _).measurable (a k)).comp (measurable_id.add
      (measurable_const (a := offset n m (t k))))).aestronglyMeasurable
  have he : ∀ᵐ w, Tendsto (fun k => G k w) atTop (𝓝 (target h i j f g w)) := by
    filter_upwards [both_apart n m] with w hw
    have ht := (point_cluster h i j hw.1 hw.2 hs hd).mul_const
      (f.val (leftBlock n m w) * g.val (rightBlock n m w))
    rw [mul_mul_mul_comm] at ht
    apply ht.congr'
    filter_upwards with k
    simp only [G,integrand,slide_eq,ha k w]
  have ht := tendsto_integral_of_dominated_convergence b hm hb hu he
  rw [target_integral] at ht
  apply ht.congr'
  filter_upwards with k
  rw [h.full.pair]
  exact integral_add_right_eq_self (fun w => h.point (Fin.append i j) w * (a k).val w)
    (offset n m (t k))

end Reverse

end TensorOS

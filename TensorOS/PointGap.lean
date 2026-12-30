module

public import TensorOS.Modulation

@[expose] public section

/-!
# One-gap kernels for unsmeared insertions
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
open MeasureTheory
open TensorOS.Oscillation (advance)
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {A : Schwinger r} {a b : Word r}

lemma chronological_translate {x : Events n} (hx : x ∈ chronological n) (v : Point) :
    x + (fun _ => v) ∈ chronological n :=
  fun _ _ hij => add_lt_add_left (hx hij) _

theorem OrderedDensity.translate (h : OrderedDensity S A) (et : E1a S)
    (i : Fin n → Index r) {x : Events n} (hx : x ∈ chronological n) (v : Point) :
    A i (x + fun _ => v) = A i x := by
  let u := fun _ : Fin n => v
  let τ := fun y => y + u
  have hc : Continuous τ := continuous_id.add continuous_const
  have hd : ContinuousOn (A i ∘ τ) (chronological n) :=
    (h.continuous i).comp hc.continuousOn (fun _ hy => chronological_translate hy v)
  refine recover (chronological_open n) (fun _ => chronological_injective) hd
    (h.continuous i) ?_ hx
  intro f hf hs
  have hm : tsupport ⇑(shiftTest v f.val) ⊆ chronological n := by
    intro y hy
    have ht : y-u ∈ tsupport ⇑f.val :=
      tsupport_comp_subset_preimage f.val (continuous_id.sub (continuous_const (y := u))) hy
    simpa only [show (fun _ : Fin n => v) = u from rfl,sub_add_cancel] using
      chronological_translate (hs ht) v
  let g : ZeroTest n := ⟨shiftTest v f.val,flat_off fun _ hy => chronological_injective (hm hy)⟩
  have he : S i g = S i f := et i v g f (fun y => by
    change f.val y = f.val (y+u-u);rw [add_sub_cancel_right])
  have hg : HasCompactSupport ⇑g.val := hf.comp_homeomorph (Homeomorph.subRight u)
  rw [← h.pairing i f hf hs,← he,h.pairing i g hg hm,
    ← integral_add_right_eq_self (fun y => A i y * g.val y) u]
  exact integral_congr_ae (ae_of_all _ fun y =>
    show A i (y+u) * f.val y = A i (y+u) * f.val (y+u-u) by rw [add_sub_cancel_right])

def pointGap (A : Schwinger r) : PairKernel (Word r) := fun a b t =>
  parity a.labels * A (joined a.labels b.labels)
    (glue a.config (b.config + advance b.size t))

def Word.later (a : Word r) (s : ℝ) (hs : 0 ≤ s) := a.shift (time s) (by rwa [time_time])

lemma pointGap_eq (A : Schwinger r) (a b : Word r) {s : ℝ} (hs : 0 ≤ s) :
    pointGap A a b s = pointForm A a (b.later s hs) := rfl

lemma pointGap_zero (A : Schwinger r) (a b : Word r) : pointGap A a b 0 = pointForm A a b := by
  have he : advance b.size 0 = 0 := funext fun _ => time_zero
  rw [pointGap,he,add_zero,pointForm]

lemma pointGap_continuous (h : OrderedDensity S A) (a b : Word r) :
    ContinuousOn (pointGap A a b) (Ici 0) := by
  have hc : Continuous (fun t => glue a.config (b.config + advance b.size t)) :=
    (seam a.size b.size).continuous.comp (f := fun t => (a.config,b.config+advance b.size t))
      (continuous_const.prodMk (continuous_const.add (continuous_pi fun _ => time_continuous)))
  exact continuousOn_const.mul ((h.continuous _).comp hc.continuousOn
    (fun s hs => glue_ordered a.positive (b.later s hs).positive))

lemma pointGap_combine (h : OrderedDensity S A) (et : E1a S)
    (a b : Word r) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    pointGap A a b (s+t) = pointForm A (a.later s hs) (b.later t ht) := by
  have he : glue a.config (b.config + advance b.size (s+t)) + (fun _ => -time s) =
      glue (a.config + advance a.size s) (b.config + advance b.size t) := by
    funext i
    cases i using Fin.addCases <;>
      simp [glue,join_order,advance,time_add]
    abel
  have hm : glue a.config (b.config + advance b.size (s+t)) ∈ chronological _ :=
    glue_ordered a.positive (b.later (s+t) (add_nonneg hs ht)).positive
  have hx := h.translate et (joined a.labels b.labels) hm (-time s)
  rw [he] at hx
  exact congrArg (parity a.labels * ·) hx.symm

lemma OrderedDensity.gap_limit (h : OrderedDensity S A)
    (p : a.Approximation) (q : b.Approximation) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun j => gap S (p.packet j) (q.packet j) t) atTop (𝓝 (pointGap A a b t)) := by
  refine ((h.form_limit p (q.shift (time t) (by rwa [time_time]))).comp
    tendsto_atTop_diagonal).congr' ?_
  filter_upwards with j
  exact (gap_eq S (p.packet j) (q.packet j) ht).symm

end TensorOS

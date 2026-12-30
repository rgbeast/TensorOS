module

public import TensorOS.Shapes

@[expose] public section

/-!
# Real geometry of a small rotation followed by a reflection cut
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
namespace Local
open TensorOS.Oscillation (advance)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s m k N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}

structure Patch (x : Events n) (w R : ℝ) : Prop where
  width : 0 < w
  small : w ≤ 1
  large : 1 ≤ R
  bound : ∀ i, ‖x i‖ ≤ R
  gaps : ∀ i j, i < j → x i 0 + 16*w ≤ x j 0

structure Ready (x : Events n) (w R : ℝ) : Prop where
  bound : ∀ i, ‖x i‖ ≤ 17*R
  safe : Gaps.Safe (5*w) (fun i => x i 0)

variable {x y : Events n}

lemma Shape.time_near (p : Shape w) (hy : y ∈ tsupport (p.probe x)) (i : Fin n) :
    |y i 0 - x i 0| ≤ 4*w :=
  (norm_le_pi_norm (y i - x i) 0).trans (p.near hy i)

lemma Patch.ordered (hx : Patch x w R) (p : Shape w) :
    tsupport (p.probe x) ⊆ chronological n := by
  intro y hy i j hij
  change y i 0 < y j 0
  linarith [abs_le.mp (p.time_near hy i),abs_le.mp (p.time_near hy j),hx.gaps i j hij,hx.width]

lemma Ready.positive (hx : Ready x w R) (hw : 0 < w) (p : Shape w) :
    tsupport (p.probe x) ⊆ positiveTimes n := by
  intro y hy
  constructor
  · intro i j hij
    change y i 0 < y j 0
    linarith [abs_le.mp (p.time_near hy i),abs_le.mp (p.time_near hy j),hx.safe.2 i j hij]
  intro i
  linarith [abs_le.mp (p.time_near hy i),hx.safe.1 i]

def slope (w R : ℝ) := w / (2*R)

namespace Patch
variable (hx : Patch x w R)
include hx

lemma slope_pos : 0 < slope w R := by
  have := hx.large; have := hx.width; unfold slope; positivity

lemma slope_le : slope w R ≤ 1 := by
  have := hx.large
  rw [slope,div_le_iff₀ (by positivity)]
  linarith [hx.small]

lemma perturb (j : Fin 4) (i : Fin n) :
    |(View.turn (slope w R) j *ᵥ x i) 0 - x i 0| ≤ w := by
  have := hx.slope_pos
  refine (View.perturbed this.le hx.slope_le j (x i)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hx.bound i) (by positivity : 0 ≤ 2*slope w R)).trans_eq ?_
  have := hx.large
  unfold slope
  field_simp

lemma rotated_gaps (j : Fin 4) (v : Point) (i l : Fin n) (hil : i < l) :
    move (View.turn (slope w R) j) v x i 0 + 14*w ≤ move (View.turn (slope w R) j) v x l 0 := by
  simp only [move,Pi.add_apply]
  linarith [abs_le.mp (hx.perturb j i),abs_le.mp (hx.perturb j l),hx.gaps i l hil]

end Patch

variable {z : Events (k+m)}

theorem Patch.prepare (hx : Patch z w R) (hm : 0 < m) (j : Fin 4) :
    let U := View.turn (slope w R) j
    ∃ v : Point, Ready (first k m (move U v z)) w R ∧
      Ready (second k m (move U v z) - advance m (2*w)) w R := by
  let U := View.turn (slope w R) j
  let a := Fin.natAdd k (⟨0,hm⟩ : Fin m)
  let c := 7*w - (U *ᵥ z a) 0
  let y := move U (time c) z
  have hw := hx.width
  have hr := hx.large
  have ha : y a 0 = 7*w := by simp [y,move,c]
  have hl (i l : Fin (k+m)) (h : i < l) : y i 0 + 14*w ≤ y l 0 := hx.rotated_gaps j _ _ _ h
  have hu (i) : ‖U *ᵥ z i‖ ≤ 4*R :=
    ((View.proper _ _).mul_bound _).trans (by have := hx.bound i; gcongr)
  have hc : ‖time c‖ ≤ 11*R := by
    apply (time_norm _).trans
    have he : |(U *ᵥ z a) 0| ≤ 4*R := (norm_le_pi_norm _ _).trans (hu a)
    exact abs_le.mpr ⟨by unfold c;linarith [hx.small,abs_le.mp he],
      by unfold c;linarith [hx.small,abs_le.mp he]⟩
  have ht (i) : ‖y i‖ ≤ 15*R :=
    (norm_add_le _ _).trans ((add_le_add (hu i) hc).trans_eq (by ring))
  refine ⟨time c,⟨fun i => ?_,fun i => ?_,fun i l hil => ?_⟩,
    ⟨fun i => ?_,fun i => ?_,fun i l hil => ?_⟩⟩
  · exact (reflect_contract _).trans ((ht (i.rev.castAdd m)).trans (by linarith))
  · change 5*w ≤ -(y (i.rev.castAdd m) 0)
    linarith [hl (i.rev.castAdd m) a (show i.rev.val < k+0 by omega)]
  · change -y (i.rev.castAdd m) 0 + 2*(5*w) ≤ -y (l.rev.castAdd m) 0
    linarith [hl (l.rev.castAdd m) (i.rev.castAdd m) (show l.rev.val < i.rev.val by simp only [Fin.val_rev]; omega)]
  · change ‖y (i.natAdd k) - time (2*w)‖ ≤ _
    apply (norm_sub_le _ _).trans
    have he := time_norm (2*w)
    rw [abs_of_pos (by positivity)] at he
    linarith [ht (i.natAdd k),hx.small]
  · change 5*w ≤ y (i.natAdd k) 0 - time (2*w) 0
    rw [time_time]
    rcases eq_or_lt_of_le (show a ≤ i.natAdd k by change k+0 ≤ k+i.val; omega) with h|h
    · rw [← h,ha]; linarith
    linarith [hl _ _ h]
  · change y (i.natAdd k) 0 - time (2*w) 0 + 2*(5*w) ≤ y (l.natAdd k) 0 - time (2*w) 0
    linarith [hl (i.natAdd k) (l.natAdd k) (by simpa using hil)]

end Local

end TensorOS

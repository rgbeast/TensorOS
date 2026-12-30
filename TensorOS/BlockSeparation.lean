module

public import TensorOS.RaisedBlocks

@[expose] public section

/-!
# A reflected factorization for arbitrary internally separated times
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

def slide (x : Events n) (y : Events m) (t : Point) : Events (n+m) :=
  Fin.append x (y + fun _ => t)

def spacePart (t : Point) : Space3 := (t 1,t 2,t 3)

lemma separate (t : Point) : time (t 0) + step (spacePart t) = t := by
  funext k
  fin_cases k <;> simp [time,step,spacePart]

lemma apart_reflect (hx : apartTimes x) : apartTimes (theta x) := by
  intro i j h
  change -x i 0 = -x j 0 at h
  exact hx (neg_inj.mp h)

lemma apart_injective (hx : apartTimes x) : Injective x :=
  fun _ _ he => hx (congrFun he 0)

lemma reflect_norm (v : Point) : ‖reflect v‖ = ‖v‖ :=
  le_antisymm (reflect_contract _) (by simpa only [reflect_twice] using reflect_contract (reflect v))

lemma theta_norm (x : Events n) : ‖theta x‖ = ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_)
  · exact (reflect_contract _).trans (norm_le_pi_norm _ _)
  · exact (reflect_norm _).symm.le.trans (norm_le_pi_norm (theta x) k)

lemma slide_injective (hx : apartTimes x) (hy : apartTimes y) (t : Point)
    (ht : height x + height y ≤ t 0) : Injective (slide x y t) := by
  refine Fin.append_injective_iff.mpr ⟨apart_injective hx,
    fun _ _ h => apart_injective hy (add_right_cancel h),fun i j he => ?_⟩
  have hi := (norm_le_pi_norm (x i) 0).trans (norm_le_pi_norm x i)
  have hj := (norm_le_pi_norm (y j) 0).trans (norm_le_pi_norm y j)
  rw [Real.norm_eq_abs] at hi hj
  have he' : x i 0 = y j 0 + t 0 := congrFun he 0
  unfold height at ht
  linarith [(abs_le.mp hi).2,(abs_le.mp hj).1]

def delay (x : Events n) (y : Events m) (t : Point) := max (t 0 - (height x + height y)) 0

lemma delay_pos (x : Events n) (y : Events m) (t : Point) : 0 ≤ delay x y t := le_max_right _ _

lemma shift_glue (x : Events n) (y : Events m) (t : Point) (ht : height x + height y ≤ t 0) :
    Fin.append (theta (rise (theta x)))
        (rise y + (fun _ => time (delay x y t)) + fun _ => step (spacePart t)) =
      move 1 (-time (height x)) (slide x y t) := by
  rw [move_one]
  funext k
  cases k using Fin.addCases
  · simp [theta,rise,slide]
    rw [show height (reflect ∘ x) = height x from congrArg (· + 1) (theta_norm x)]
  · simp only [slide,Fin.append_right,rise,Pi.add_apply,delay,max_eq_left (sub_nonneg.mpr ht)]
    have hh : time (t 0 - (height x + height y)) = time (t 0) - time (height x) - time (height y) := by
      rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq,← time_add,← time_add]
      congr 1
      ring
    rw [hh]
    conv_rhs => rw [← separate t]
    abel

theorem slide_form (i : Fin n → Index r) (j : Fin m → Index r)
    (hx : apartTimes x) (hy : apartTimes y) (t : Point) (ht : height x + height y ≤ t 0) :
    pointForm h.point (raised i (apart_reflect hx))
      (((raised j hy).later (delay x y t) (delay_pos x y t)).across (spacePart t)) =
      parity i * h.point (Fin.append i j) (slide x y t) := by
  rw [raised_pair h,shift_glue x y t ht,h.translate _ _ (slide_injective hx hy t ht)]

end Reverse

end TensorOS

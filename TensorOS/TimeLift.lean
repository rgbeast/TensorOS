module

public import TensorOS.RayLimits
public import TensorOS.RayCarrier
public import TensorWightman.TimeSections

@[expose] public section

/-!
# Coordinates for time sections

The auxiliary function wave ignores all imaginary spatial parts. Its
continuity and bounds on the difference tube will be used only along
time rays. There is no claim that it is holomorphic in space.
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
open MeasureTheory JointVacuum Forward
open TimeSections (up up_mem)
namespace Chronos
open Complex (I)
variable {n : ℕ} {G : FunctionAt n} {a : Events n → ℂ} {u w : Fin n → ℝ}
  {v : Events n} {T : Functional n}

def clock (z : ComplexPoints n) (k : Fin n) := -I * z k 0

def wave (G : FunctionAt n) (z : ComplexPoints n) := G (realPart z) (clock z)

lemma clock_diff (n : ℕ) : Differentiable ℂ (@clock n) := by
  unfold clock; fun_prop

@[simp] lemma clock_re (z : ComplexPoints n) (k : Fin n) :
    (clock z k).re = imagPart z k 0 := by simp [clock,imagPart]

lemma clock_mem {z : ComplexPoints n} (hz : z ∈ domain (afterFirst n)) :
    clock z ∈ tube n := by
  intro i j hij
  simp only [clock_re]
  exact TimeSections.times_mem hz hij

lemma clock_point (x y : Events n) (k : Fin n) :
    clock (point x y) k = (y k 0 : ℂ) - I * (x k 0 : ℂ) := by
  simp [clock,point,mul_add,mul_assoc,mul_comm I,sub_eq_add_neg,add_comm]

def ticks (x : Events n) := fun k => x k 0

lemma up_apply (u : Fin n → ℝ) (k : Fin n) : up u k = time (u k) := by
  ext j; fin_cases j <;> simp [TimeSections.up,time]

@[simp] lemma up_time (u : Fin n → ℝ) (k : Fin n) : up u k 0 = u k := rfl

lemma up_smul (s : ℝ) (u : Fin n → ℝ) : up (s • u) = s • up u := by
  funext k; simp only [Pi.smul_apply,smul_eq_mul,up_apply,time_mul]

lemma up_add (u v : Fin n → ℝ) : up (u+v) = up u + up v := by
  funext k; simp only [Pi.add_apply,up_apply,time_add]

lemma wick_split (x : Events n) :
    TensorOS.wick x = point (fun k => Sites.spatial (x k)) (up (ticks x)) := by
  funext k i
  by_cases hi : i = 0 <;> simp [TensorOS.wick,Wightman.Multiplet.multiplier,
    Sites.spatial,point,ticks,up_apply,time,hi,mul_comm]

lemma Continues.at_wick (h : Continues a G) {x : Events n} (hx : x ∈ chronological n) :
    wave G (TensorOS.wick x) = a x := by
  rw [wave,wick_split,real_point,show clock _ = Newton.asComplex (ticks x) from
    funext fun i => by rw [clock_point,up_time,Sites.spatial_zero];simp [Newton.asComplex]]
  have he : Sites.config (fun k => Sites.spatial (x k)) (ticks x) = x := by
    funext k; simp [Sites.config,ticks,Sites.spatial]
  rw [h.trace _ (ticks x) hx,he]

lemma Continues.wave_continuous (h : Continues a G) :
    ContinuousOn (wave G) (domain (afterFirst n)) := by
  intro z hz
  exact ((h.continuous (Forward.realPart z) _ (clock_mem hz)).comp (f := fun w => (Forward.realPart w,clock w)) (x := z)
    ((real_continuous n).prodMk (clock_diff n).continuous).continuousAt).continuousWithinAt

lemma weak_add {y : Events n} (hy : y ∈ Directions (afterFirst n))
    (hv : Forward.Margin (afterFirst n) 0 v) :
    y + v ∈ Directions (afterFirst n) := fun j hj =>
  lt_of_lt_of_le (add_pos_of_pos_of_nonneg (hy j hj) (hv j hj)) (margin_add _ _ _)

theorem Continues.lifted (h : Continues a G) (hu : StrictMono u)
    (hv : Forward.Margin (afterFirst n) 0 v) (x : Events n) :
    DifferentiableOn ℂ (fun z => liftHeight (wave G) v (ray x (up u) z)) Reeh.upper := by
  let p := fun z => ray x (up u) z + point 0 v
  have hp := (ray_differentiable x (up u)).add_const (point 0 v)
  have hm (z : ℂ) (hz : z ∈ Reeh.upper) : p z ∈ domain (afterFirst n) := by
    dsimp only [p]
    rw [ray_eq,add_point]
    exact point_mem _ (weak_add (directions_smul (up_mem hu) hz) hv)
  apply ((h.holomorphic x).comp ((clock_diff n).comp hp).differentiableOn
    (fun z hz => clock_mem (hm z hz))).congr
  intro z _
  dsimp only [wave,liftHeight,Function.comp_apply]
  apply congrFun
  apply h.spatial_eq
  intro k
  rw [ray_eq,add_point,real_point,add_zero]
  simp only [Pi.add_apply,Pi.smul_apply,up_apply,Sites.spatial,time_add,← time_mul,time_time]
  abel

end Chronos

end TensorOS

module

public import TensorOS.TranslationBounds

@[expose] public section

/-!
# Ordered positive times and Euclidean time reflection

The left block is reversed when it is reflected. This puts the joined
configuration in increasing order with a gap about time zero.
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
open JointVacuum (chamber translateTest changeVariables onEach join_order)
open Lists (Cut)
variable {n m : ℕ}

def positiveTimes (n : ℕ) : Set (Events n) :=
  {x | x ∈ chronological n ∧ ∀ i, 0 < x i 0}

lemma positiveTimes_iff {x : Events n} :
    x ∈ positiveTimes n ↔ Forward.asFour n x ∈ chamber n := by
  cases n with
  | zero => exact ⟨fun _ i => Fin.elim0 i,
      fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  | succ n =>
    let y := Forward.asFour (n+1) x
    change (Multi.ordered y ∧ ∀ i, 0 < (y i).1) ↔ Multi.delta _ y ∈ Tube.positive (n+1)
    rw [Multi.delta_first]
    refine ⟨fun h => (Multi.gaps_positive (h.2 0)).mpr h.1,fun h => ?_⟩
    have h0 : 0 < (y 0).1 := by simpa only [Multi.gaps_zero] using! h 0
    have ht := (Multi.gaps_positive h0).mp h
    exact ⟨ht,fun i => h0.trans_le (ht.monotone (Fin.zero_le i))⟩

lemma positiveTimes_open (n : ℕ) : IsOpen (positiveTimes n) := by
  rw [show positiveTimes n = (Forward.asFour n) ⁻¹' chamber n from Set.ext fun _ => positiveTimes_iff]
  exact (JointVacuum.chamber_open n).preimage (Forward.asFour n).continuous

def time (s : ℝ) : Point := fun i => if i = 0 then s else 0

@[simp] lemma time_time (s : ℝ) : time s 0 = s := ite_eq_left rfl
@[simp] lemma time_zero : time 0 = 0 := by ext; simp [time]

lemma time_add (s t : ℝ) : time (s+t) = time s + time t := by
  funext i
  by_cases hi : i = 0 <;> simp [time, hi]

lemma time_mul (s t : ℝ) : time (s*t) = s • time t := by
  funext i
  by_cases hi : i = 0 <;> simp [time, hi]

lemma time_continuous : Continuous time := by
  rw [show time = (fun s : ℝ => s • time 1) from
    funext fun s => by rw [← time_mul, mul_one]]
  fun_prop

def reflect : Point ≃L[ℝ] Point := LinearEquiv.toContinuousLinearEquiv {
  toFun := fun x i => if i = 0 then -x i else x i
  invFun := fun x i => if i = 0 then -x i else x i
  left_inv := by intro x; funext i; by_cases hi : i = 0 <;> simp [hi]
  right_inv := by intro x; funext i; by_cases hi : i = 0 <;> simp [hi]
  map_add' := by
    intro x y
    funext i
    by_cases hi : i = 0 <;> simp [hi,add_comm]
  map_smul' := by
    intro c x
    funext i
    by_cases hi : i = 0 <;> simp [hi] }

@[simp] lemma reflect_twice (x : Point) : reflect (reflect x) = x := reflect.symm_apply_apply x

@[simp] lemma reflect_time (s : ℝ) : reflect (time s) = -time s := by
  funext i
  change (if i = 0 then -time s i else time s i) = -(time s i)
  by_cases hi : i = 0 <;> simp [time, hi]

def glue (x : Events n) (y : Events m) := (Cut.atLength n m).join (reflect ∘ x) y

def first (n m : ℕ) (z : Events (n+m)) : Events n :=
  fun i => reflect (z (Fin.castAdd m i.rev))

def second (n m : ℕ) (z : Events (n+m)) : Events m := z ∘ Fin.natAdd n

lemma first_cont (n m : ℕ) : Continuous (first n m) :=
  continuous_pi fun _ => reflect.continuous.comp (continuous_apply _)

lemma second_cont (n m : ℕ) : Continuous (second n m) :=
  continuous_pi fun _ => continuous_apply _

@[simp] lemma first_glue (x : Events n) (y : Events m) : first n m (glue x y) = x := by
  ext i
  simp [first, glue, join_order]

@[simp] lemma second_glue (x : Events n) (y : Events m) : second n m (glue x y) = y := by
  ext i
  simp [second, glue, join_order]

@[simp] lemma glue_first_second (z : Events (n+m)) : glue (first n m z) (second n m z) = z := by
  funext i
  cases i using Fin.addCases <;> simp [glue, first, second, join_order]

lemma asFour_glue (x : Events n) (y : Events m) :
    Forward.asFour _ (glue x y) =
      (Cut.atLength n m).reflectJoin (Forward.asFour n x,Forward.asFour m y) := by
  let c := fun v : Point => Last.pos.symm (front.symm v)
  change c ∘ (Cut.atLength n m).join _ _ = (Cut.atLength n m).join
    (Corr.rt ∘ Forward.asFour n x) (Forward.asFour m y)
  rw [Lists.Cut.join_map]
  rfl

lemma glue_ordered {x : Events n} {y : Events m} (hx : x ∈ positiveTimes n)
    (hy : y ∈ positiveTimes m) : glue x y ∈ chronological (n+m) := by
  change Multi.ordered (Forward.asFour _ (glue x y))
  rw [asFour_glue]
  exact Lists.Cut.reflectJoin_ordered _ (positiveTimes_iff.mp hx) (positiveTimes_iff.mp hy)

def seam (n m : ℕ) : Events n × Events m ≃ₜ Events (n+m) where
  toFun p := glue p.1 p.2
  invFun z := (first n m z, second n m z)
  left_inv p := Prod.ext (first_glue _ _) (second_glue _ _)
  right_inv z := glue_first_second z
  continuous_toFun := by
    have h (p : Events n × Events m) : glue p.1 p.2 =
        (Forward.asFour _).symm ((Cut.atLength n m).reflectJoin
          (Forward.asFour n p.1,Forward.asFour m p.2)) := by
      rw [← asFour_glue, ContinuousLinearEquiv.symm_apply_apply]
    simp_rw [h]
    fun_prop
  continuous_invFun := (first_cont n m).prodMk (second_cont n m)

lemma positive_shift {x : Events n} {a : Point} (hs : 0 ≤ a 0)
    (h : x - (fun _ => a) ∈ positiveTimes n) : x ∈ positiveTimes n := by
  constructor
  · intro i j hij
    exact (sub_lt_sub_iff_right _).mp (h.1 hij)
  · exact fun i => hs.trans_lt (sub_pos.mp (h.2 i))

def shiftTest (a : Point) (f : Test n) := translateTest (fun _ => a) f

lemma shift_support {a : Point} {f : Test n} (ha : 0 ≤ a 0)
    (hf : tsupport ⇑f ⊆ positiveTimes n) : tsupport ⇑(shiftTest a f) ⊆ positiveTimes n := by
  intro x hx
  exact positive_shift ha (hf (tsupport_comp_subset_preimage f
    (continuous_id.sub (continuous_const (y := fun _ => a))) hx))

end TensorOS

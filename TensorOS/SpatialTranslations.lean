module

public import TensorOS.PointStates

@[expose] public section

/-!
# Unitary spatial translations on the Euclidean Hilbert space

Simultaneous spatial translations leave the reflected form unchanged.
Density and the inverse translation produce a unitary, which also acts
on all point states when ordered continuous densities exist.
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
open scoped InnerProductSpace
open JointVacuum (spatially lattice)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}

def step (b : Space3) : Point := ![0,b.1,b.2.1,b.2.2]

@[simp] lemma step_time (b : Space3) : step b 0 = 0 := rfl

@[simp] lemma reflect_step (b : Space3) : reflect (step b) = step b := by
  funext i
  change (if i = 0 then -step b i else step b i) = _
  by_cases hi : i = 0 <;> simp [hi]

@[simp] lemma step_zero : step 0 = 0 := by ext i; fin_cases i <;> rfl

lemma step_add (b c : Space3) : step (b+c) = step b + step c := by
  ext i
  fin_cases i <;> simp [step]

lemma step_continuous : Continuous step := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [step] <;> fun_prop

def Packet.across (a : Packet r) (b : Space3) := a.shift (step b) le_rfl

def Word.across (a : Word r) (b : Space3) := a.shift (step b) le_rfl

lemma Word.across_config (a : Word r) (b : Space3) :
    Forward.asFour _ (a.across b).config = spatially (Forward.asFour _ a.config) b := by
  change Forward.asFour a.size (a.config + fun _ => step b) = _
  rw [map_add]
  rfl

@[simp] lemma Packet.across_zero (a : Packet r) : a.across 0 = a := by
  have e : step 0 = time 0 := by rw [step_zero,time_zero]
  unfold across
  exact (show a.shift (step 0) le_rfl = a.later 0 le_rfl from by unfold later; congr 1).trans
    a.later_zero

lemma Packet.across_add (a : Packet r) (b c : Space3) :
    (a.across b).across c = a.across (c+b) := by
  have he : shiftTest (step c) (shiftTest (step b) a.test) = shiftTest (step (c+b)) a.test := by
    apply SchwartzMap.ext
    intro x
    change a.test (x - (fun _ => step c) - fun _ => step b) =
      a.test (x - fun _ => step (c+b))
    rw [step_add,sub_sub]
    rfl
  unfold across shift
  congr 1

lemma Packet.across_surjective (b : Space3) : Surjective (fun a : Packet r => a.across b) :=
  fun a => ⟨a.across (-b),by dsimp only; rw [Packet.across_add,add_neg_cancel,Packet.across_zero]⟩

lemma E1a.across_both (et : E1a S) (a b : Packet r) (d : Space3) :
    reflectedForm S (a.across d) (b.across d) = reflectedForm S a b := by
  refine (Packet.combine a b et (step d) (step d) le_rfl le_rfl).trans ?_
  have he : step d - reflect (step d) = step 0 := by simp
  have h : b.shift (step d - reflect (step d)) (Packet.shifted_nonneg (x := step d) (y := step d) le_rfl le_rfl) =
      b.across 0 := by unfold Packet.across; congr 1
  rw [h,b.across_zero]

namespace E2
variable (e : E2 S) (et : E1a S)

include et in
lemma spatial_exists (d : Space3) :
    ∃ U : e.Space ≃ₗᵢ[ℂ] e.Space, ∀ a, U (e.vector a) = e.vector (a.across d) := by
  refine Gram.unitary (a := e.vector) (b := fun a => e.vector (a.across d))
    ?_ e.reflectionSpace.total.test ?_
  · intro a b
    rw [e.gram,e.gram,et.across_both]
  · intro x hx
    apply e.reflectionSpace.total.test
    intro a
    obtain ⟨p,rfl⟩ := Packet.across_surjective d a
    exact hx p

def spatial (d : Space3) := (e.spatial_exists et d).choose

theorem spatial_vector (a : Packet r) (d : Space3) :
    e.spatial et d (e.vector a) = e.vector (a.across d) :=
  (e.spatial_exists et d).choose_spec a

theorem spatial_state (h : OrderedDensity S A) (a : Word r) (d : Space3) :
    e.spatial et d (e.state a) = e.state (a.across d) := by
  have hl := ((e.spatial et d).continuous.tendsto _).comp (e.state_limit h a.approximation)
  refine tendsto_nhds_unique (hl.congr' ?_)
    (e.state_limit h (a.approximation.shift (step d) le_rfl))
  filter_upwards with k
  exact e.spatial_vector et _ _

end E2

end TensorOS

module

public import TensorOS.ClockKernel

@[expose] public section

/-!
# Complex-time point states in the original OS reflection space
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
namespace PositiveClock
open Complex (I)
open Metric
open Newton (disk asComplex)
open Sites
variable {n m : ℕ} {z : Fin n → ℂ} {w : Fin m → ℂ}
open JointVacuum (join_order)
open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
    {i : Fin n → Index r} {j : Fin m → Index r} {x : Events n} {y : Events m}
variable (i : Fin n → Index r) (j : Fin m → Index r) (x : Events n) (y : Events m)

def along (e : E2 S) (p : Chart z) : e.Space := DiskGram.series (nodes i x p e) p.stop

theorem along_inner (h : OrderedDensity S A) (et : E1a S) (e : E2 S)
    (p : Chart z) (q : Chart w) :
    ⟪along i x e p,along j y e q⟫_ℂ = kernel A i j x y (conj ∘ z) w := by
  have hp := (regular i i x x p p h et e).bounded (nodes_inner i i x x p p h et e)
  have hq := (regular j j y y q q h et e).bounded (nodes_inner j j y y q q h et e)
  have he := (regular i j x y p q h et e).mixed hp hq
    (nodes_inner i j x y p q h et e) p.inside q.inside
  unfold pulled at he
  rw [p.conjugate,q.endpoint] at he
  exact he

theorem along_unique (h : OrderedDensity S A) (et : E1a S) (e : E2 S)
    (p q : Chart z) : along i x e p = along i x e q := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simp only [inner_sub_left,inner_sub_right,along_inner i i x x h et e,sub_self]

def ket (e : E2 S) (z : Fin n → ℂ) : e.Space := by
  classical
  exact if hz : z ∈ window n then along i x e (Classical.choice (chart hz)) else 0

lemma ket_eq (h : OrderedDensity S A) (et : E1a S) (e : E2 S) (p : Chart z) :
    ket i x e z = along i x e p := by
  have hz : z ∈ window n := p.endpoint ▸ p.contained _ (ball_subset_closedBall p.inside)
  unfold ket
  rw [dite_eq_left hz]
  exact along_unique i x h et e _ _

theorem ket_inner (h : OrderedDensity S A) (et : E1a S) (e : E2 S)
    (hz : z ∈ window n) (hw : w ∈ window m) :
    ⟪ket i x e z,ket j y e w⟫_ℂ = kernel A i j x y (conj ∘ z) w := by
  obtain ⟨p⟩ := chart hz
  obtain ⟨q⟩ := chart hw
  rw [ket_eq i x h et e p,ket_eq j y h et e q,along_inner i j x y h et e]

def constant {t : Fin n → ℝ} (ht : asComplex t ∈ window n) : Chart (asComplex t) where
  place := fun _ => asComplex t
  stop := Hardy.a 0
  inside := Newton.a_mem 0
  endpoint := rfl
  diff := fun _ _ => differentiableAt_const _
  contained := fun _ _ => ht
  real := fun _ => rfl

theorem ket_real (h : OrderedDensity S A) (et : E1a S) (e : E2 S)
    {t : Fin n → ℝ} (ht : asComplex t ∈ window n) :
    ket i x e (asComplex t) = e.state ⟨n,i,config x t,positiveConfig ht x⟩ := by
  rw [ket_eq i x h et e (constant ht)]
  exact DiskGram.sample (nodes i x (constant ht) e) 0

end PositiveClock

end TensorOS

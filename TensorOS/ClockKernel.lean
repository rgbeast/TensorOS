module

public import TensorOS.ClockJoin

@[expose] public section

/-!
# Pulling the unsmeared reflected Gram kernel back to compact bidisks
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
    (p : Chart z) (q : Chart w)

lemma kernel_diff (h : OrderedDensity S A) (et : E1a S) (e : E2 S)
    (hz : z ∈ window n) (hw : w ∈ window m) :
    DifferentiableAt ℂ (Function.uncurry (kernel A i j x y)) (z,w) := by
  have hd := (Chronos.qualitative h et e (joined i j)).holomorphic (joined x y)
  exact ((hd.differentiableAt ((Chronos.tube_open _).mem_nhds (pair_mem hz hw))).comp
    (z,w) (pair_diff _)).const_mul (parity i)

def pulled (A : Schwinger r) (u v : ℂ) := kernel A i j x y (p.place u) (q.place v)

theorem regular (h : OrderedDensity S A) (et : E1a S) (e : E2 S) :
    DiskGram.Regular (pulled i j x y p q A) := by
  let K := Function.uncurry (pulled i j x y p q A)
  let D := closedBall (0:ℂ) 1
  have hd (t : ℂ × ℂ) (ht : t ∈ D ×ˢ D) : DifferentiableAt ℂ K t := by
    have hu := (p.diff _ ht.1).comp t differentiableAt_fst
    have hv := (q.diff _ ht.2).comp t differentiableAt_snd
    exact (kernel_diff i j x y h et e (p.contained _ ht.1) (q.contained _ ht.2)).comp t
      (f := fun t => (p.place t.1,q.place t.2)) (hu.prodMk hv)
  have hc : ContinuousOn K (D ×ˢ D) :=
    fun _ ht => (hd _ ht).continuousAt.continuousWithinAt
  obtain ⟨B,hb⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hc
  refine ⟨fun v hv u hu => ?_,fun u hu v hv => ?_,
    ⟨B,fun u hu v hv => hb (u,v) ⟨ball_subset_closedBall hu,ball_subset_closedBall hv⟩⟩⟩
  · have he := hd (u,v) ⟨ball_subset_closedBall hu,ball_subset_closedBall hv⟩
    exact (he.comp u (f := fun u => (u,v)) (differentiableAt_id.prodMk (differentiableAt_const v))).differentiableWithinAt
  · have he := hd (u,v) ⟨ball_subset_closedBall hu,ball_subset_closedBall hv⟩
    exact (he.comp v (f := fun v => (u,v)) ((differentiableAt_const u).prodMk differentiableAt_id)).differentiableWithinAt

def word (k : ℕ) : Word r :=
  ⟨n,i,config x (fun a => (p.place (Hardy.a k) a).re),
    positiveConfig (p.contained _ (ball_subset_closedBall (Newton.a_mem k))) x⟩

def nodes (e : E2 S) (k : ℕ) := e.state (word i x p k)

lemma nodes_inner (h : OrderedDensity S A) (et : E1a S) (e : E2 S) (a b : ℕ) :
    ⟪nodes i x p e a,nodes j y q e b⟫_ℂ = pulled i j x y p q A (Hardy.a a) (Hardy.a b) := by
  unfold nodes pulled
  rw [e.point_inner h,p.real a,q.real b]
  refine (kernel_real h et e i j x y ?_ ?_).symm
  · rw [← p.real a]
    exact p.contained _ (ball_subset_closedBall (Newton.a_mem _))
  · rw [← q.real b]
    exact q.contained _ (ball_subset_closedBall (Newton.a_mem _))

end PositiveClock

end TensorOS

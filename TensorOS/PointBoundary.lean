module

public import TensorOS.PointExtension

@[expose] public section

/-!
# Reconstruction directly from tensor point functions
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


namespace TensorOS.PointOS

open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}
variable {A : Schwinger r} {S : Distributions r}

open ComponentData (Kernels Kinematics Clustering WightmanAxioms PointwiseLocal)
variable {B : Kernels r} {F H : AnalyticData.Family r}

/-- No distribution, tube, time operator or Hilbert space in the input. -/
structure Axioms (A : Schwinger r) : Prop where
  unit : ∀ i : Fin 0 → Index r, A i 0 = 1
  continuous : ∀ {n : ℕ} (i : Fin n → Index r), ContinuousOn (A i) (clear n)
  covariant : Covariant A
  positive : MatrixPositive (pointForm A)
  symmetric : Permutation A
  growth : Growth A

theorem Axioms.input (a : Axioms A) : Input A := by
  refine ⟨a.unit,?_,a.covariant,a.positive,a.symmetric⟩
  intro n i
  refine ⟨a.continuous i,?_⟩
  cases n with
  | zero =>
    refine ⟨1,0,zero_le_one,?_⟩
    intro x δ _
    rw [Subsingleton.elim x 0,pow_zero,mul_one]
    exact ((congrArg norm (a.unit i)).trans norm_one).le
  | succ n =>
    obtain ⟨D,u,v,hD,hg⟩ := a.growth _ (finite_range fun j => (i j).1)
    exact ⟨_,_,by positivity,hg (Nat.succ_pos n) i (fun j => mem_range_self j)⟩

theorem Axioms.original (a : Axioms A) : OriginalGrowth (integrate a.input.regular) :=
  (growth_iff a.input.basic a.input.full).mp a.growth

theorem extension_iff : Axioms A ↔
    ∃! X : Distributions r, FullDensity X A ∧ Basic X ∧ OriginalGrowth X := by
  refine ⟨fun a => ⟨_,⟨a.input.full,a.input.basic,a.original⟩,
    fun _ h => determine h.1 a.input.full⟩,?_⟩
  rintro ⟨_,⟨d,h,g⟩,_⟩
  have b := of_basic h d
  exact ⟨b.unit,fun i => (b.regular i).continuous,b.covariant,b.positive,b.symmetric,
    (growth_iff h d).mpr g⟩

/-- A continuation only prescribes the trace off the diagonals. -/
structure Continues (A : Schwinger r) (F : AnalyticData.Family r) : Prop where
  analytic : ∀ {n : ℕ} (i : Fin n → Index r), AnalyticOnNhd ℂ (F i) (rotated n)
  trace : ∀ {n : ℕ} (i : Fin n → Index r), EqOn (euclideanTrace F i) (A i) (clear n)

theorem Continues.unique (h : Continues A F) (k : Continues A H) (i : Fin n → Index r) :
    EqOn (F i) (H i) (rotated n) :=
  rotated_unique (h.analytic i).differentiableOn (k.analytic i).differentiableOn
    fun _ hx => mul_left_cancel₀ (factors_ne i) ((h.trace i hx).trans (k.trace i hx).symm)

def Boundary (A : Schwinger r) (B : Kernels r) :=
  ∃ F : AnalyticData.Family r, Continues A F ∧ AnalyticData.Represents F B

theorem boundary_iff (d : FullDensity S A) : Boundary A B ↔ FullBoundary S B := by
  constructor
  · rintro ⟨F,h,k⟩
    have hm (n : ℕ) (i : Fin n → Index r) : Moderate (euclideanTrace F i) := by
      obtain ⟨hc,C,N,hC,hb⟩ := d.moderate i
      refine ⟨hc.congr (h.trace i),C,N,hC,?_⟩
      intro x δ hx
      rw [h.trace i hx.clear]
      exact hb x δ hx
    refine ⟨F,⟨h.analytic,fun i => hm _ i,fun i => (hm _ i).integrable,?_⟩,k⟩
    intro n i f
    rw [d.pair,Reverse.flat_congr (h.trace i) f]
  rintro ⟨F,h,k⟩
  exact ⟨F,⟨h.analytic,fun i => h.density.unique d i⟩,k⟩

theorem cluster_iff (h : Basic S) (d : FullDensity S A) :
    Reverse.MixedDecay A ↔ E4 S :=
  mixed_iff h.normalized h.invariance h.positive h.symmetry d.ordered

theorem reconstruct (a : Axioms A) :
    ∃! B : Kernels r, Boundary A B ∧ Kinematics B ∧ OutputGrowth B ∧ PointwiseLocal B ∧
      (Reverse.MixedDecay A ↔ Clustering B) := by
  obtain ⟨B,⟨hb,k,g⟩,_⟩ := tensor_os_basic a.input.basic a.original
  have h := a.input.basic
  have d := a.input.full
  exact ⟨B,⟨(boundary_iff d).mpr hb,k,g,hb.ordered.pointwise_local h,
    (cluster_iff h d).trans (hb.cluster_iff h)⟩,fun _ t => ((boundary_iff d).mp t.1).unique hb⟩

theorem reconstruct_clustered (a : Axioms A) (c : Reverse.MixedDecay A) :
    ∃! B : Kernels r, Boundary A B ∧ WightmanAxioms B ∧ OutputGrowth B := by
  have h := a.input.basic
  have d := a.input.full
  have e := h.with_cluster ((cluster_iff h d).mp c)
  obtain ⟨B,⟨b,w,g⟩,_⟩ := tensor_os_original e a.original
  exact ⟨B,⟨(boundary_iff d).mpr b,w,g⟩,fun _ t => ((boundary_iff d).mp t.1).unique b⟩

end TensorOS.PointOS

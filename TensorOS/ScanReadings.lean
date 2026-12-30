module

public import TensorOS.ScanStates
public import TensorOS.ScanCluster

@[expose] public section

/-!
# Intrinsic spectral and vacuum tests on points and real products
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


namespace TensorOS.Scan

open TopologicalSpace Metric
open scoped InnerProductSpace
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Tag : Type} {r : Tag → ℕ} {A : Schwinger r} {S : Distributions r}

open ComponentData (Kernels WightmanAxioms)
variable {B : Kernels r} {s μ : ℝ}
variable (X : Centers)

def word (x : Pos n) (i : Fin n → Index r) (j k : ℕ) : Word r :=
  ⟨n,i,center x j k,positive x j k⟩

def points (X : Centers) (A : Schwinger r) : Readings r :=
  fun n i k t =>
    let a := word (X n) i (direction k) k
    (PointOS.centered A t a a).re

def products (X : Centers) (P : CompactOS.Data r) : Readings r :=
  fun n i k t => CompactOS.signal P t (chain (X n) i (direction k) k)

lemma point_law (hd : OrderedDensity S A) (h : Basic S) :
    Observes h.positive h.invariance.translation X (points X A) := by
  let e : E2 S := h.positive
  intro n i
  refine ⟨fun j k => e.point i (center (X n) j k),tracks (X n) (e.point i),
    (e.point_cont hd i (X n).property).tendsto.comp (converges (X n) direction),?_⟩
  intro k t ht
  change ‖e.residual h.invariance.translation (t/2)
    (e.point i (center (X n) (direction k) k))‖^2 = _
  rw [e.point_eq _ (positive _ _ _)]
  exact PointOS.centered_norm e h.invariance.translation h.normalized hd
    (word (X n) i (direction k) k) ht

lemma product_law (hd : OrderedDensity S A) (h : Basic S) :
    Observes h.positive h.invariance.translation X (products X (CompactOS.restrict S)) := by
  let e : E2 S := h.positive
  intro n i
  refine ⟨samples e (X n) i,product_tracks e hd h.invariance i (X n),
    samples_limit e hd h.invariance i (X n) direction,?_⟩
  intro k t ht
  rw [products,CompactOS.signal_eq _ ht]
  exact e.residual_packet h.invariance.translation h.normalized _ ht

theorem point_gap (hd : OrderedDensity S A) (h : Basic S) (hs : 0 < s) (μ : ℝ) :
    GridGap S s μ ↔ Upper (points X A) s (Real.exp (-(s*μ))) :=
  (point_law X hd h).gap_iff hd h.normalized h.invariance hs μ

theorem point_cluster (hd : OrderedDensity S A) (h : Basic S) :
    Small (points X A) ↔ E4 S :=
  (point_law X hd h).cluster_iff hd h.normalized h.invariance h.symmetry

theorem point_energy (hd : OrderedDensity S A) (b : FullBoundary S B) (w : WightmanAxioms B)
    (hs : 0 < s) (μ : ℝ) : EnergyGap w μ ↔ Upper (points X A) s (Real.exp (-(s*μ))) :=
  (b.gap w hs μ).trans (point_gap X hd (b.axioms w).1.basic hs μ)

theorem product_gap (h : Basic S) (hs : 0 < s) (μ : ℝ) :
    GridGap S s μ ↔ Upper (products X (CompactOS.restrict S)) s (Real.exp (-(s*μ))) := by
  have d := E2.ordered h.positive h.normalized h.invariance
  exact (product_law X d h).gap_iff d h.normalized h.invariance hs μ

theorem product_returns (h : Basic S) (hs : 0 < s) (μ : ℝ) :
    GridGap S s μ ↔ Returns (products X (CompactOS.restrict S)) s (Real.exp (-(s*μ))) := by
  have d := E2.ordered h.positive h.normalized h.invariance
  exact (product_law X d h).returns_iff d h.normalized h.invariance hs μ

theorem product_cluster (h : Basic S) :
    Small (products X (CompactOS.restrict S)) ↔ E4 S := by
  have d := E2.ordered h.positive h.normalized h.invariance
  exact (product_law X d h).cluster_iff d h.normalized h.invariance h.symmetry

theorem product_energy (b : FullBoundary S B) (w : WightmanAxioms B) (hs : 0 < s) (μ : ℝ) :
    EnergyGap w μ ↔ Upper (products X (CompactOS.restrict S)) s (Real.exp (-(s*μ))) :=
  (b.gap w hs μ).trans (product_gap X (b.axioms w).1.basic hs μ)

theorem gap_reconstruction {P : CompactOS.Data r} (h : CompactOS.Axioms P)
    (hg : Returns (products X P) s (Real.exp (-(s*μ)))) (hs : 0 < s) (hm : 0 < μ) :
    ∃! S : Distributions r, @Eq (CompactOS.Data r) (CompactOS.restrict S) P ∧
      Euclidean S ∧ OriginalGrowth S ∧ ∃! B : Kernels r, FullBoundary S B ∧
        OutputGrowth B ∧ ∃ w : WightmanAxioms B, EnergyGap w μ := by
  obtain ⟨Y,⟨e,a,_⟩,_⟩ := CompactOS.extension_iff.mp h
  apply CompactOS.gap_reconstruction h _ hs hm
  rw [← e,CompactOS.grid_iff a hs,product_returns X a hs μ,e]
  exact hg

end TensorOS.Scan

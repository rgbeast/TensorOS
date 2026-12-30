module

public import TensorOS.TemporalEmbedding
public import TensorOS.LaplaceEquivalence

@[expose] public section

/-!
# Exact temporal growth criterion for a tempered spectral reconstruction

Here the degree and constant can be chosen independently for each word.
The analytic function being tested has already been constructed from the
Euclidean input, before imposing any growth assumption.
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
open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {B : Kernels r}
  {F : AnalyticData.Family r} {i : Fin n → Index r} {G : Chronos.FunctionAt n}

theorem Chronos.Trace.growth (h : Chronos.Trace (A i) G) (ha : OrderedDensity S A)
    (hb : Boundary S B) : Chronos.Growth G := by
  obtain ⟨F,hm,hr⟩ := hb
  obtain ⟨C,N,hC,hb⟩ := (hr i).supported.growth
  refine ⟨C,N,hC,fun x z δ hd hu hz => ?_⟩
  have ht := Chronos.margin_mem hd hz
  rw [h.identify ha hm (represented_holomorphic hr) x ht,norm_mul,Separated.factors_norm,one_mul]
  apply (congrArg norm ((hr i).agrees (Chronos.place_mem x ht))).le.trans
  apply (hb δ hd hu _ (Chronos.place_margin x hz)).trans
  unfold Chronos.weight
  rw [add_assoc 1 ‖x‖]
  gcongr
  exact Chronos.place_bound _ _

def TemporalBound (S : Distributions r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r), Chronos.Growth (Chronos.extension (recovered S) i)

theorem TemporalBound.boundary (g : TemporalBound S) (u : Normalized S) (e : E1 S) (p : E2 S) :
    ∃ B, TimeBoundary (recovered S) (Chronos.extension (recovered S)) B := by
  have he (n : ℕ) (i : Fin n → Index r) := Chronos.continues_iff.mpr ⟨(p.temporal u e).2 i,g i⟩
  choose B hB using fun n (i : Fin n → Index r) => (he n i).tempered.exists
  exact ⟨fun {_} i => B _ i,fun i => ⟨he _ i,hB _ i⟩⟩

theorem TemporalBound.extension (g : TemporalBound S) (u : Normalized S) (e : E1 S) (p : E2 S) :
    Extends S := by
  obtain ⟨B,h⟩ := g.boundary u e p
  have ha := p.ordered u e
  exact fun {_} i => h.extend ha (h.stable ha e) i

theorem temporal_iff (u : Normalized S) (e : E1 S) (p : E2 S) :
    TemporalBound S ↔ Extends S := by
  refine ⟨fun h => h.extension u e p,fun h => ?_⟩
  obtain ⟨F,hm,hr⟩ := extends_iff.mp h
  have hb : Boundary S hr.boundary := ⟨F,hm,hr.represents⟩
  exact fun {_} i => ((p.temporal u e).2 i).growth (p.ordered u e) hb

theorem temporal_iff_laplace (u : Normalized S) (e : E1 S) (p : E2 S) :
    TemporalBound S ↔ LaplaceBound S :=
  (temporal_iff u e p).trans e.laplace_iff.symm

theorem temporal_correspondence : (Euclidean S ∧ TemporalBound S) ↔
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B :=
  (and_congr_right (fun h : Euclidean S =>
    temporal_iff h.normalized h.invariance h.positive)).trans correspondence

end TensorOS

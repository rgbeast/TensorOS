module

public import TensorOS.TimeBoundary
public import TensorOS.Reconstruction

@[expose] public section

/-!
# Reduction of the full analytic continuation to a support statement

The temporal boundary retains Euclidean component normalization.
Its nonzero scalar factor is removed only when constructing the
canonical Fourier–Laplace kernel.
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

lemma supported_smul (hs : Supported (afterFirst n) T) (c : ℂ) :
    Supported (afterFirst n) (c • T) := by
  intro f hf hz
  change c * relative T f = 0
  rw [hs f hf hz,mul_zero]

theorem TimeTrace.identify (t : TimeTrace G T) (h : Continues a G)
    (hs : Supported (afterFirst n) T) (c : ℂ) (hu : StrictMono u) (x : Events n) :
    c * wave G (point x (up u)) =
      kernel (afterFirst n) (c • T) (point x (up u)) := by
  let B := fun z => c * wave G z
  have ht : Trace B (up u) (c • T) := by
    intro f _
    apply ((t u hu f).const_mul c).congr
    intro s
    rw [evaluate,← integral_const_mul]
    simp only [B,mul_assoc]
  have he := (supported_smul hs c).extension
  exact TimeSections.slice ht (he.trace (up_mem hu)) (up_mem hu)
    (continuousOn_const.mul h.wave_continuous)
    (fun x => (h.ray hu).holomorphic x |>.const_mul c) he.holomorphic x

theorem TimeTrace.recover (t : TimeTrace G T) (h : Continues a G)
    (hs : Supported (afterFirst n) T) (c : ℂ) {x : Events n} (hx : x ∈ chronological n) :
    c * a x = kernel (afterFirst n) (c • T) (TensorOS.wick x) := by
  rw [← h.at_wick hx,wick_split]
  exact t.identify h hs c hx _

end Chronos

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {G : Chronos.Family r}
  {B : ComponentData.Kernels r}

/-- Time traces are in the Euclidean tensor basis. -/
def TimeBoundary (A : Schwinger r) (G : Chronos.Family r) (B : ComponentData.Kernels r) :=
  ∀ {n : ℕ} (i : Fin n → Index r), Chronos.Continues (A i) (G i) ∧ Chronos.TimeTrace (G i) (B i)

theorem OSGrowth.time_boundary (g : OSGrowth S) (unit : Normalized S) (et : E1 S) (e : E2 S) :
    ∃ A G B, OrderedDensity S A ∧ TimeBoundary A G B := by
  obtain ⟨A,G,ha,hg⟩ := g.temporal unit et e
  choose B hB using fun (n : ℕ) (i : Fin n → Index r) => (hg i).tempered.exists
  exact ⟨A,G,fun {_} i => B _ i,ha,fun i => ⟨hg i,hB _ i⟩⟩

theorem TimeBoundary.extension (h : TimeBoundary A G B) (ha : OrderedDensity S A)
    (hs : ∀ {n : ℕ} (i : Fin n → Index r), Supported (afterFirst n) (B i)) :
    Extends S := by
  intro n i
  let c := (factors i)⁻¹
  have hb := Chronos.supported_smul (hs i) c
  have hr : Represents (afterFirst n) (kernel (afterFirst n) (c • B i)) (c • B i) :=
    ⟨hb,hb.full_boundary,fun _ _ => rfl⟩
  refine ⟨_,AnalyticData.controlled_iff.mpr ⟨_,hr,fun _ k => k.boundary.unique hr.boundary⟩,
    fun f hc he => ?_⟩
  rw [ha.pairing i _ hc he]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f.val x = 0
  · simp [hx]
  rw [← (h i).2.recover (h i).1 (hs i) c (he (subset_tsupport _ hx)),
    show c = (factors i)⁻¹ from rfl,mul_inv_cancel_left₀ (factors_ne _)]

end TensorOS

module

public import TensorOS.BinaryLag
public import TensorOS.MeasurableThreshold

@[expose] public section

/-!
# Recovery of the exact energy endpoint from the binary comparisons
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

open scoped ENNReal
open ComponentData (Kernels WightmanAxioms)
variable {B : Kernels r} {s : ℝ}
variable {e : E2 S} {et : E1a S} {D : Readings r} {X : Centers}

namespace Schedule
variable (u : Schedule r)

open scoped Classical in
def decode (bits : ℕ → Bool) : ℝ≥0∞ :=
  ⨆ q : ℚ, if u.Pass bits q then ENNReal.ofReal q else 0

theorem pass_gδ [Countable Tag] (q : ℚ) : IsGδ {bits | u.Pass bits q} := by
  simp only [Pass,frequently_atTop,Set.ofPred_forall]
  refine IsGδ.iInter fun n => IsGδ.iInter fun i => IsGδ.iInter fun j =>
    IsGδ.iInter fun N => IsOpen.isGδ ?_
  apply isOpen_iff_forall_mem_open.mpr
  rintro v ⟨k,hk,he,hj,hv⟩
  refine ⟨{b : ℕ → Bool | b k = true},fun b hb => ⟨k,hk,he,hj,hb⟩,?_,hv⟩
  have hc : Continuous (fun b : ℕ → Bool => b k) := continuous_apply k
  exact (isOpen_discrete ({true} : Set Bool)).preimage hc

theorem measurable [Countable Tag] : Measurable u.decode := by
  unfold decode
  exact Measurable.iSup fun q => Measurable.ite (u.pass_gδ q).measurableSet
    measurable_const measurable_const

variable {u} {bits : ℕ → Bool}

theorem Reliable.decode_eq (h : u.Reliable D s bits) (o : Observes e et X D)
    (hd : OrderedDensity S A) (p : Basic S) (hs : 0 < s) :
    u.decode bits = Threshold.energy S s := by
  have hh (q : ℚ) : u.Pass bits q ↔ ENNReal.ofReal q ≤ Threshold.energy S s :=
    (h.gap_iff o hd p.normalized p.invariance hs q).trans (Threshold.energy_iff p hs _)
  apply le_antisymm
  · unfold decode
    refine iSup_le fun q => ?_
    split
    · next he => exact (hh q).mp he
    · exact bot_le
  by_contra! hs'
  obtain ⟨q,_,hq,hq'⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hs'
  have ha := (hh q).mpr hq'.le
  apply hq.not_ge
  unfold decode
  exact le_iSup_of_le q (by rw [ite_eq_left ha]; exact le_rfl)

theorem Reliable.product (X : Centers) (p : Basic S) (hs : 0 < s)
    (h : u.Reliable (products X (CompactOS.restrict S)) s bits) :
    u.decode bits = Threshold.energy S s := by
  have d := E2.ordered p.positive p.normalized p.invariance
  exact h.decode_eq (product_law X d p) d p hs

theorem Reliable.energy (X : Centers) (b : FullBoundary S B) (w : WightmanAxioms B) (hs : 0 < s)
    (h : u.Reliable (products X (CompactOS.restrict S)) s bits) (μ : ℝ) :
    EnergyGap w μ ↔ ENNReal.ofReal μ ≤ u.decode bits := by
  rw [h.product X (b.axioms w).1.basic hs,Threshold.physical b w hs μ]

/-- A completely specified sequence of questions once a schedule and
centres are chosen. The answer is a countable limit. -/
theorem recover (u : Schedule r) (X : Centers) (p : Basic S) (hs : 0 < s) :
    u.decode (u.encode s (products X (CompactOS.restrict S))) = Threshold.energy S s :=
  (u.reliable s _).product X p hs

theorem bit_reconstruction {P : CompactOS.Data r} (X : Centers) (p : CompactOS.Axioms P)
    (hs : 0 < s) (h : u.Reliable (products X P) s bits) (g : 0 < u.decode bits) :
    ∃! Y : Distributions r, @Eq (CompactOS.Data r) (CompactOS.restrict Y) P ∧ Euclidean Y ∧
      OriginalGrowth Y ∧ ∃! B : Kernels r, FullBoundary Y B ∧ OutputGrowth B ∧
        ∃ w : WightmanAxioms B, ∀ μ : ℝ, EnergyGap w μ ↔ ENNReal.ofReal μ ≤ u.decode bits := by
  obtain ⟨Y,⟨e,a,b⟩,_⟩ := CompactOS.extension_iff.mp p
  have hr : u.Reliable (products X (CompactOS.restrict Y)) s bits := by rw [e]; exact h
  obtain ⟨z,hz,hz'⟩ := exists_between g
  have htop := hz'.trans_le le_top
  have hm := ENNReal.toReal_pos hz.ne' htop.ne
  have he : GridGap Y s z.toReal := (Threshold.energy_iff a hs _).mpr (by
    rw [ENNReal.ofReal_toReal htop.ne,← hr.product X a hs]; exact hz'.le)
  have hy := a.gapped he hs hm
  obtain ⟨C,⟨u,w,hc⟩,_⟩ := tensor_os_original hy b
  exact ⟨Y,⟨e,hy,b,C,⟨u,hc,w,hr.energy X u w hs⟩,fun _ k => k.1.unique u⟩,
    fun _ k => CompactOS.restrict_injective (k.1.trans e.symm)⟩

end Schedule

end TensorOS.Scan

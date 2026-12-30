module

public import TensorOS.QuadraticRecovery
public import TensorOS.ChannelMixing

@[expose] public section

/-!
# Reconstruction of the unique hierarchy compatible with real quadratic readings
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


namespace TensorOS.CompactOS

open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ} {P Q : Data r}

open ComponentData (Kernels Kinematics Clustering PointwiseLocal)

lemma mirror_separation {δ : ℝ} {f : CoreTest n}
    (h : ∀ y, f.val y ≠ 0 → Shell.EuclideanSep y δ) :
    ∀ y, (mirror n f).val y ≠ 0 → Shell.EuclideanSep y δ := by
  intro y hy j k he
  have h0 : f.val (theta y) ≠ 0 := fun e => hy (by rw [mirror_apply,e,map_zero])
  refine (h _ h0 j k he).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  by_cases e : i = 0 <;> simp [theta,reflect,e]
  ring

theorem part_channels (h : Shell.Channels (fun _ => P)) :
    Shell.Channels (fun _ => hermitianPart P) := by
  obtain ⟨C,p,hc,hg⟩ := h
  refine ⟨C,p,hc,?_⟩
  intro n hn i δ hd f hs
  have he := hg hn i hd (mirror n f) (mirror_separation hs)
  rw [mirror_integral] at he
  refine (part_bound i f).trans ?_
  linarith [hg hn i hd f hs]

theorem Weak.compatible (p : Weak P) {X : Distributions r} (x : Basic X) (g : OriginalGrowth X) :
    Equivalent P (restrict X) ↔
      @Eq (Data r) (restrict X) (hermitianPart P) := by
  have h : Axioms (restrict X) := axioms_iff.mpr ⟨x,g⟩
  rw [← part_eq_iff p h.weak,part_eq_of_self_dual h.self_dual,eq_comm]

/-- Recover exactly the hierarchy measured by the real part of the
quadratic form. The original data agree with it precisely in the
Hermitian case. Cluster is tested on the recovered compact data. -/
theorem Weak.reconstruct (p : Weak P) :
    ∃! X : Distributions r, Equivalent P (restrict X) ∧ Basic X ∧ OriginalGrowth X ∧
      (@Eq (Data r) (restrict X) P ↔ Positive P) ∧
      ∃! B : Kernels r, FullBoundary X B ∧ Kinematics B ∧ OutputGrowth B ∧
        PointwiseLocal B ∧ (Cluster (hermitianPart P) ↔ Clustering B) := by
  obtain ⟨X,⟨e,h,g,b⟩,_⟩ := CompactOS.reconstruct p.part
  refine ⟨X,⟨(p.compatible h g).mpr e,h,g,?_,b⟩,?_⟩
  · rw [e,p.fixed_iff]
    exact ⟨fun a => a.positive,fun t => ⟨p.unit,p.invariance,t,p.growth⟩⟩
  rintro Y ⟨c,t,u,_⟩
  exact restrict_injective (((p.compatible t u).mp c).trans e.symm)

end TensorOS.CompactOS

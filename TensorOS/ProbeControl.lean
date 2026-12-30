module

public import TensorOS.CompactProbes

@[expose] public section

/-!
# A single Lipschitz bound for all packet entries over a compact chamber set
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
namespace Sampling
open Metric
open MeasureTheory
open scoped InnerProductSpace NNReal
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
    {n m : ℕ} {x : Events n} {y : Events m} {δ : ℝ}

lemma entry (h : OrderedDensity S A) (i : Fin n → Index r)
    (p : Spot x δ) (q : Spot y δ) (j : Fin m → Index r)
    {C : ℝ≥0} (hl : LipschitzOnWith C (A (joined i j)) (closedBall (glue x y) δ))
    (hd : 0 < δ) :
    ‖reflectedForm S (LocalTest.packet i p.toLocalTest) (LocalTest.packet j q.toLocalTest) -
      parity i * A (joined i j) (glue x y)‖ ≤ C*δ := by
  let a := LocalTest.packet i p.toLocalTest
  let b := LocalTest.packet j q.toLocalTest
  have hp := p.normalized.pair q.normalized
  have hs : tsupport ⇑(reflectedProduct p.f q.f) ⊆ chronological (n+m) := a.ordered b
  have he : S (joined i j) (a.pair b) =
      ∫ z, A (joined i j) z * reflectedProduct p.f q.f z :=
    h.pairing (joined i j) (a.pair b) hp.compact hs
  change ‖parity i * S (joined i j) (a.pair b) - parity i * A (joined i j) (glue x y)‖ ≤ _
  rw [← mul_sub,norm_mul,parity_norm,one_mul,he]
  refine probe_error (x := glue x y) (chronological_open (n+m)) (h.continuous (joined i j)) hp hs ?_
  intro a ha
  have hm := p.close q ha
  rw [← dist_eq_norm]
  exact (hl.dist_le_mul _ hm _ (mem_closedBall_self hd.le)).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hm) (NNReal.coe_nonneg _))

theorem uniform_entries (h : OrderedDensity S A) (e : E1 S) (p : E2 S)
    (i : Fin n → Index r) {K : Set (Events n)} (hc : IsCompact K) (hs : K ⊆ positiveTimes n) :
    ∃ ε > 0, ∃ C : ℝ≥0, ∀ {x y : Events n}, x ∈ K → y ∈ K →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ ε → ∀ (a : Spot x δ) (b : Spot y δ),
        ‖reflectedForm S (LocalTest.packet i a.toLocalTest) (LocalTest.packet i b.toLocalTest) -
          parity i * A (joined i i) (glue x y)‖ ≤ C*δ := by
  have hh : seam n n '' (K ×ˢ K) ⊆ chronological (n+n) := by
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact glue_ordered (hs hx) (hs hy)
  obtain ⟨ε,hε,C,hl⟩ := compact_lipschitz (chronological_open _)
    ((hc.prod hc).image (seam n n).continuous) hh (h.real_analytic e p (joined i i))
  refine ⟨ε,hε,C,fun {x y} hx hy {δ} hd hu a b => entry h i a b i (hl.mono ?_) hd⟩
  exact (closedBall_subset_closedBall hu).trans
    (closedBall_subset_cthickening (E := seam n n '' (K ×ˢ K)) (x := glue x y) ⟨(x,y),⟨hx,hy⟩,rfl⟩ ε)

end Sampling

end TensorOS

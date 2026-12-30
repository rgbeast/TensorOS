module

public import TensorOS.CompactWords
public import TensorOS.SiteContinuity

@[expose] public section

/-!
# Joint continuation at ordered points without an arity growth axiom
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
open Gaps
namespace Sites
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {A : Schwinger r} {R δ : ℝ}
variable {ι : Type} [Fintype ι] {i : Fin n → Index r} {p : Marks ι n}

lemma branch_pair (H : OrderedDensity S A) (et : E1a S) (e : E2 S)
    (hn : 0 < n) (i : Fin n → Index r) (p : Marks ι n) (hd : 0 < δ) (x : Events n) :
    DifferentiableOn ℂ (branch A i p δ x) (Newton.times ι) ∧
      ∀ t, Newton.positive t → branch A i p δ x (Newton.asComplex t) = scheduled A i x p δ t := by
  let B := blocks H et hd (Set.range i) ‖x‖
  let a := fun j => (⟨(i j,x j),Set.mem_range_self j,norm_le_pi_norm x j⟩ : allowed (Set.range i) ‖x‖)
  exact B.qualitative (H.hankel et e) (bounded_words H et hd (Set.finite_range i) (norm_nonneg x))
    hn p a

lemma branch_bounds (H : OrderedDensity S A) (et : E1a S) (e : E2 S)
    (hn : 0 < n) (i : Fin n → Index r) (p : Marks ι n) (hd : 0 < δ) (x : Events n) :
    NormalFamily.Bounds (branch A i p δ) (𝓝 x) (Newton.times ι) := by
  intro z hz
  let R := ‖x‖+1
  let B := blocks H et hd (Set.range i) R
  have hp : 0 ≤ R := by unfold R; positivity
  have hb := B.bounded (bounded_words H et hd (Set.finite_range i) hp)
  obtain ⟨d,hd',hs,C,hC⟩ := B.closed.locally_bounded (H.hankel et e) hb n hz
  refine ⟨d,hd',hs,C,?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖x‖))] with y hy
  let a := fun j => (⟨(i j,y j),Set.mem_range_self j,(norm_le_pi_norm y j).trans hy.le⟩ :
    allowed (Set.range i) R)
  exact hC _ (B.member hn p a)

theorem branches (H : OrderedDensity S A) (et : E1a S) (e : E2 S)
    (hn : 0 < n) (i : Fin n → Index r) (p : Marks ι n) : Branches A i p := by
  have he := fun {δ} (hd : 0 < δ) => branch_pair H et e hn i p hd
  refine ⟨fun {_} hd _ x => (he hd x).1,fun {_} hd _ x => (he hd x).2,?_⟩
  intro δ hd _ x z hz
  refine parametric_continuity (Newton.times_open _) (Newton.real_determines _)
    (fun x => (he hd x).1) (branch_bounds H et e hn i p hd) ?_ hz
  rintro _ ⟨j,rfl⟩
  have ht : Newton.positive (Newton.sample ∘ j) := fun _ => Newton.sample_pos _
  simp_rw [(he hd _).2 _ ht]
  exact scheduled_cont H hd i p ht

end Sites

end TensorOS

module

public import TensorOS.LocalLaplace
public import TensorOS.InversionSequence

@[expose] public section

/-!
# A countable family of real-domain inequalities on a determining system

The test and the number on the right are independent of the hierarchy.
Only two discrete choices, a natural constant and a finite set of Schwartz
seminorms, are allowed to depend on the word.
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
open MeasureTheory
open JointVacuum (relative TailSupport ShiftInvariant)
open Forward (carrier complexPhase phase_interior)
open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {S : Distributions r}
namespace Laplace
variable {f g : ZeroTest n} {p q : RawTest n} {T : JointVacuum.Functional n}

open scoped NNReal
namespace Determining
variable (V : Determining n) {L : ZeroTest n →L[ℂ] ℂ}

def cost (s : Finset (ℕ × ℕ)) (j : ℕ) :=
  s.sup (schwartzSeminormFamily ℂ (Points n) ℂ) (V.momentum j)

def checked (L : ZeroTest n →L[ℂ] ℂ) :=
  ∃ (C : ℕ) (s : Finset (ℕ × ℕ)), ∀ j, ‖L (V.probe j)‖ ≤ C * V.cost s j

theorem estimate_of_checks {P : Seminorm ℂ (RawTest n)} (hc : Continuous P)
    (h : ∀ j, ‖L (V.probe j)‖ ≤ P (V.momentum j)) :
    ∀ f p, Represents f p → f ∈ V.space → ‖L f‖ ≤ P p := by
  intro f p hp he
  have hd : DenseRange V.sequence := V.sequence_exists.choose_spec.1
  let a (x : graph V.space) := ‖L x.val.1‖
  let b (x : graph V.space) := P x.val.2
  have ha : Continuous a := (L.continuous.comp continuous_subtype_val.fst).norm
  have hb : Continuous b := hc.comp continuous_subtype_val.snd
  exact hd.induction_on (p := fun x => a x ≤ b x) ⟨(f,p),hp,he⟩ (isClosed_le ha hb) h

theorem checked_iff : V.checked L ↔ V.estimate L := by
  constructor
  · rintro ⟨C,s,h⟩
    let p := s.sup (schwartzSeminormFamily ℂ (Points n) ℂ)
    have hc : Continuous p := Seminorm.continuous_finsetSup fun i _ =>
      (schwartz_withSeminorms ℂ (Points n) ℂ).continuous_seminorm i
    let P : Seminorm ℂ (RawTest n) := (C : ℝ≥0) • p
    have hp : Continuous P := hc.const_smul (C : ℝ≥0)
    refine ⟨P,hp,V.estimate_of_checks hp fun j => ?_⟩
    simpa [P,p,cost,NNReal.smul_def,smul_eq_mul] using h j
  · rintro ⟨P,hc,h⟩
    obtain ⟨s,A,_,hA⟩ := Seminorm.bound_of_continuous
      (schwartz_withSeminorms ℂ (Points n) ℂ) P hc
    obtain ⟨C,hC⟩ := exists_nat_ge (A:ℝ)
    exact ⟨C,s,fun j => (h _ _ (V.probe_spec j) (V.probe_mem j)).trans
      ((hA _).trans (mul_le_mul_of_nonneg_right hC (apply_nonneg _ _)))⟩

end Determining
end Laplace

def CheckLaplace (V : ∀ n, Laplace.Determining n) (S : Distributions r) :=
  ∀ {n : ℕ} (i : Fin n → Index r), (V n).checked (S i)

theorem check_laplace_iff (V : ∀ n, Laplace.Determining n)
    (u : Normalized S) (e : E1 S) (h : E2 S) :
    CheckLaplace V S ↔ LaplaceBound S := by
  constructor
  · intro b
    exact e.laplace_iff.mpr fun {n} i => (V n).extend ((V n).checked_iff.mp (b i)) u e h
  · intro b n i
    obtain ⟨P,hc,he⟩ := b i
    exact (V n).checked_iff.mpr ⟨P,hc,fun f p hp _ => he f p hp⟩

theorem checked_correspondence (V : ∀ n, Laplace.Determining n) :
    (Euclidean S ∧ CheckLaplace V S) ↔ ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B :=
  (and_congr_right (fun e : Euclidean S =>
    check_laplace_iff V e.normalized e.invariance e.positive)).trans euclidean_iff

end TensorOS

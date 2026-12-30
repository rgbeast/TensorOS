module

public import TensorOS.OrderedAnalyticity
public import TensorOS.QualitativeRate

@[expose] public section

/-!
# Real-analytic densities on all separated configurations from normalized E0–E3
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
namespace Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {i : Fin n → Index r}
    {x : Events n} {d : ℝ}

lemma Chart.place_analytic (p : Chart n) (x : Events n) : AnalyticAt ℝ p.place x := by
  let M : Events n →L[ℝ] Events n := LinearMap.toContinuousLinearMap {
    toFun := p.place
    map_add' := by
      intro a b
      funext i
      rw [Pi.add_apply,place_apply,place_apply,place_apply,Pi.add_apply,mulVec_add]
    map_smul' := by
      intro c a
      funext i
      rw [Pi.smul_apply,place_apply,place_apply,Pi.smul_apply,mulVec_smul]
      rfl }
  exact M.analyticAt x

theorem fromOrdered_analytic (h : OrderedDensity S A) (e : E1 S) (p : E2 S) (s : E3 S)
    (i : Fin n → Index r) : AnalyticOnNhd ℝ (fromOrdered A i) (clear n) := by
  intro x hx
  obtain ⟨P,hP⟩ := Chart.cover x hx
  have he : AnalyticAt ℝ (P.value A i) x := by
    unfold Chart.value
    apply Finset.univ.analyticAt_fun_sum
    intro b _
    exact analyticAt_const.mul
      ((h.real_analytic e p (reindex i b ∘ P.perm) _ hP).comp (P.place_analytic x))
  exact he.congr ((fromOrdered_chart h e s P i).symm.eventuallyEq_of_mem
    (P.patch_open.mem_nhds hP))

end Separated

open Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A D : Schwinger r}

/-- A real-analytic density with ordinary absolutely convergent pairings.
No value is prescribed on a coincidence diagonal. -/
structure FullDensity (S : Distributions r) (A : Schwinger r) : Prop where
  analytic : ∀ {n : ℕ} (i : Fin n → Index r), AnalyticOnNhd ℝ (A i) (clear n)
  moderate : ∀ {n : ℕ} (i : Fin n → Index r), Moderate (A i)
  pair : ∀ {n : ℕ} (i : Fin n → Index r) (f : ZeroTest n), S i f = ∫ x, A i x * f.val x

theorem FullDensity.integrable (h : FullDensity S A) (i : Fin n → Index r) (f : ZeroTest n) :
    Integrable (fun x => A i x * f.val x) := (h.moderate i).integrable f

theorem FullDensity.ordered (h : FullDensity S A) : OrderedDensity S A :=
  ⟨fun i => (h.moderate i).continuous.mono (fun _ hx => chronological_injective hx),
    fun i f _ _ => h.pair i f⟩

theorem FullDensity.unique (h : FullDensity S A) (k : FullDensity S D) (i : Fin n → Index r) :
    EqOn (A i) (D i) (clear n) :=
  TensorOS.recover (clear_open n) (fun _ hx => hx) (h.moderate i).continuous (k.moderate i).continuous
    fun f _ _ => (h.pair i f).symm.trans (k.pair i f)

def densityOf (S : Distributions r) : Schwinger r := fromOrdered (recovered S)

theorem E2.full_density (p : E2 S) (u : Normalized S) (e : E1 S) (s : E3 S) :
    FullDensity S (densityOf S) :=
  ⟨fun i => fromOrdered_analytic (p.ordered u e) e p s i,fun i => fromOrdered_moderate u e p s i,
    fun i => fromOrdered_pair (p.ordered u e) e s i (fromOrdered_moderate u e p s i)⟩

end TensorOS

module

public import TensorOS.BoostFlow
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

/-!
# Propagation of zeros by a weak boost Ward identity

An arity-wise identity on compact tests extends to Schwartz tests
by cutoff approximation. The number of words in the orbit of a
fixed species list is finite even for an infinite set of species.
Uniqueness for the resulting linear system is all that is needed.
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
open JointVacuum
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : ComponentData.Kernels r}

def form (B : ComponentData.Kernels r) (i : Fin n → Index r) : Test n →L[ℂ] ℂ :=
  (B i).comp (transport n).toContinuousLinearMap

def Ward (B : ComponentData.Kernels r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (d : Axis), ∃ c : Indices i → ℂ,
    ∀ f : Test n, HasCompactSupport ⇑f →
      form B i (Flow.rate (Boost.generator d n) f) =
        ∑ j : Indices i, c j * form B (reindex i j) f

theorem Ward.schwartz (h : Ward B) (i : Fin n → Index r) (d : Axis) :
    ∃ c : Indices i → ℂ, ∀ f : Test n,
      form B i (Flow.rate (Boost.generator d n) f) =
        ∑ j : Indices i, c j * form B (reindex i j) f := by
  obtain ⟨c,hc⟩ := h i d
  refine ⟨c,fun f => ?_⟩
  have ha : Tendsto (fun t => f - Carriers.tail f t) atTop (𝓝 f) := by
    simpa only [sub_zero] using! (tendsto_const_nhds (x := f)).sub (Carriers.tail_small f)
  apply tendsto_nhds_unique (((form B i).continuous.comp (Flow.rate
    (Boost.generator d n)).continuous).continuousAt.tendsto.comp ha)
  apply (tendsto_finsetSum _ (fun j _ => ((form B (reindex i j)).continuous.continuousAt.tendsto.comp
    ha).const_mul (c j))).congr
  exact fun t => (hc _ (Carriers.compact f t)).symm

lemma zero_solution {ι : Type} [Fintype ι] {u : ℝ → ι → ℂ}
    (M : Matrix ι ι ℂ) (h : ∀ s i,
      HasDerivAt (fun t => u t i) (∑ j, M i j * u s j) s)
    {s : ℝ} (hs : u s = 0) : u = 0 := by
  let L := (Matrix.mulVecLin M).toContinuousLinearMap
  apply ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => L)
    (fun _ => L.lipschitzWith.lipschitzOnWith) _ _ hs
  · exact fun t => ⟨hasDerivAt_pi.mpr (h t),mem_univ _⟩
  intro t
  refine ⟨?_,mem_univ _⟩
  simp only [Pi.zero_apply,map_zero]
  exact hasDerivAt_const _ _

theorem Ward.stable (h : Ward B) : Stable B := by
  intro n i b f hz
  obtain ⟨d,s,rfl⟩ := param_surjective b
  choose c hc using fun j : Indices i => h.schwartz (reindex i j) d
  let F := fun t => changeVariables (Boost.path d n t) f
  let u := fun t j => form B (reindex i j) (F t)
  have hd (t : ℝ) (j : Indices i) :
      HasDerivAt (fun r => u r j) (∑ k : Indices i, c j k * u t k) t := by
    have he := Boost.pull_deriv d (form B (reindex i j)) f t
    rw [hc j] at he
    exact he
  have hs : u s = 0 := funext hz
  have hu := zero_solution (u := u) (Matrix.of c) hd hs
  have h0 := congrFun (congrFun hu 0) (fun k => (i k).2)
  have he : F 0 = f := SchwartzMap.ext fun x => congrArg f (Boost.path_zero d x)
  dsimp only [u,Pi.zero_apply] at h0
  rw [he] at h0
  exact h0

end TensorOS

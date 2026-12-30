module

public import TensorOS.ScanReadings

@[expose] public section

/-!
# Local totality of shrinking real products for each admissible thinning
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

open CompactOS
variable (e : E2 S) (h : OrderedDensity S A) (p : E1 S) (X : Centers)
include h p

/-- The retained chains need only return infinitely often on each ray.
The choice of which returns to retain may depend on the component word. -/
theorem product_total {P : Chain r → Prop}
    (hp : ∀ n (i : Fin n → Index r) j, ∃ᶠ k in atTop, P (chain (X n) i j k)) :
    Last.Total (fun a : {a : Chain r // P a} => e.vector a.val.packet) := by
  apply Reeh.total_of_inner
  intro u hu
  apply (e.state_total h).test
  intro a
  have hz : ∀ j, ∃ᶠ k in atTop, innerSL ℂ u (samples e (X a.size) a.labels j k) = 0 :=
    fun j => (hp a.size a.labels j).mono fun k hk => hu ⟨chain _ _ _ _,hk⟩
  have he := (product_tracks e h p a.labels (X a.size)).zero
    (e.point_analytic h p a.labels) hz a.config a.positive
  rw [innerSL_apply_apply,e.point_eq _ a.positive] at he
  change ⟪e.state a,u⟫_ℂ = 0
  rw [← inner_conj_symm]
  exact (congrArg conj he).trans (map_zero _)

def chosen (X : Centers) (K : ℕ → ℕ) (a : Chain r) :=
  ∃ n i k, K n ≤ k ∧ chain (X n) i (direction k) k = a

theorem chosen_total (K : ℕ → ℕ) :
    Last.Total (fun a : {a : Chain r // chosen X K a} => e.vector a.val.packet) := by
  apply product_total e h p X
  intro n i j
  exact ((returns j).and_eventually (eventually_ge_atTop (K n))).mono
    fun k hk => ⟨n,i,k,hk.2,by rw [hk.1]⟩

theorem local_total {U : ∀ n, Set (Events n)} (hu : ∀ n, U n ∈ 𝓝 (X n).val) :
    Last.Total (fun a : {a : Chain r // tsupport ⇑a.slab.test ⊆ U a.size} =>
      e.vector a.val.packet) := by
  apply product_total e h p X
  intro n _ j
  exact (shrink (X n) (fun _ => j) (hu n)).frequently

theorem point_total {P : Word r → Prop}
    (hp : ∀ n (i : Fin n → Index r) j, ∃ᶠ k in atTop, P (word (X n) i j k)) :
    Last.Total (fun a : {a : Word r // P a} => e.state a.val) := by
  apply Reeh.total_of_inner
  intro u hu
  apply (e.state_total h).test
  intro a
  have hz : ∀ j, ∃ᶠ k in atTop, innerSL ℂ u
      (e.point a.labels (center (X a.size) j k)) = 0 := by
    intro j
    refine (hp a.size a.labels j).mono fun k hk => ?_
    rw [e.point_eq _ (positive _ _ _)]
    exact hu ⟨word _ _ _ _,hk⟩
  have he := (tracks (X a.size) (e.point a.labels)).zero (e.point_analytic h p a.labels)
    (L := innerSL ℂ u) hz a.config a.positive
  rw [innerSL_apply_apply,e.point_eq _ a.positive] at he
  change ⟪e.state a,u⟫_ℂ = 0
  rw [← inner_conj_symm]
  exact (congrArg conj he).trans (map_zero _)

end TensorOS.Scan

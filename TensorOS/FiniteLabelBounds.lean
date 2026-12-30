module

public import TensorOS.ChannelMixing

@[expose] public section

/-!
# Two-sided growth under finite changes of field coordinates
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


namespace TensorOS.Shell

open MeasureTheory CompactOS
variable {I J : Type} {r : I → ℕ}

/-- An OS II estimate on every finite alphabet. Each letter is a component. -/
def Uniform (X : Forms J) : Prop :=
  ∀ T : Set J, T.Finite → ∃ (D : ℝ) (a b : ℕ), 0 < D ∧
    ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → J, (∀ j, i j ∈ T) →
      Bound (X n i) ((D * (n:ℝ)^a)^n) (n*b)

theorem uniform_iff {P : Data r} : Uniform (fun _ => P) ↔ Growth P := by
  constructor
  · exact fun h T ht => h _ (components.finite r ht)
  intro g T ht
  obtain ⟨D,a,b,hD,h⟩ := g _ (ht.image Sigma.fst)
  exact ⟨D,a,b,hD,fun hn i hi => h hn i fun j => mem_image_of_mem Sigma.fst (hi j)⟩

theorem Uniform.mix {X : Forms J} (g : Uniform X) (u : Mixing I J) :
    Uniform (u.apply X) := by
  intro T ht
  let d (i : I) := ∑ l, ‖u.weight i l‖
  obtain ⟨M,hM⟩ := (ht.image d).bddAbove
  have hT : (⋃ i ∈ T, range (u.atom i)).Finite :=
    ht.biUnion (fun i _ => finite_range _)
  obtain ⟨D,a,b,hD,h⟩ := g _ hT
  let C := max 1 M
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨C*D,a,b,by positivity,?_⟩
  intro n hn i hi δ R hd hu hr f hs
  let L := ((1+R)/δ)^(n*b) * ∫ y, ‖f.val y‖
  have hL : 0 ≤ L := mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hp : (∏ k, d (i k)) ≤ C^n := by
    have : (∏ k, d (i k)) ≤ ∏ _ : Fin n, C :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (fun k _ => (hM (mem_image_of_mem d (hi k))).trans (le_max_right ..))
    simpa using this
  rw [mul_assoc (((C*D) * (n:ℝ)^a)^n),mul_assoc C,mul_pow C, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hp
    (mul_nonneg (by positivity : 0 ≤ (D * (n:ℝ)^a)^n) hL))
  unfold d
  rw [Fintype.prod_sum,Finset.sum_mul]
  simp only [Mixing.apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun l _ => ?_
  let v (k : Fin n) := u.atom (i k) (l k)
  have hv (k : Fin n) : v k ∈ ⋃ i ∈ T, range (u.atom i) :=
    mem_iUnion₂.mpr ⟨i k,hi k,mem_range_self _⟩
  rw [norm_mul,norm_prod]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc,L] using h hn v hv hd hu hr f hs)
    (by positivity)

end TensorOS.Shell

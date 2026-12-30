module

public import TensorOS.OrthogonalMoments

@[expose] public section

/-!
# Finite tensor coordinates from continuous orthogonal orbits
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


namespace TensorOS.Cartesian

open MeasureTheory
variable {n m : ℕ}

structure DegreePair where
  degree : ℕ
  left : Tuple degree
  right : Tuple degree

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def coefficient (f : C(Group4,E)) (a b : Tuple n) : E :=
  ∫ R, coordinate a b R • f R ∂measure

def orbit (f : C(Group4,E)) (u : DegreePair) := coefficient f u.left u.right

omit [FiniteDimensional ℝ E] in
lemma coefficient_int (f : C(Group4,E)) (a b : Tuple n) :
    Integrable (fun R => coordinate a b R • f R) measure :=
  ((coordinate a b).continuous.smul f.continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)

/-- Every orbit vector belongs to the algebraic span, with no closure. -/
theorem mem_span (f : C(Group4,E)) (U : Group4) :
    f U ∈ Submodule.span ℝ (Set.range (orbit f)) := by
  by_contra hn
  obtain ⟨l,hl,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let L := l.toContinuousLinearMap
  refine hl (moments (L.continuous.comp f.continuous) ?_ U)
  intro n a b
  have hv : L (coefficient f a b) = 0 := by
    rw [← Submodule.mem_bot ℝ,← he]
    exact ⟨orbit f ⟨n,a,b⟩,Submodule.subset_span (mem_range_self _),rfl⟩
  rw [coefficient,← L.integral_comp_comm (coefficient_int f a b)] at hv
  simpa only [map_smul,smul_eq_mul,Function.comp_apply] using hv

omit [FiniteDimensional ℝ E] in
lemma finite_sum {I : Type} (u : I → E) {x : E}
    (h : x ∈ Submodule.span ℝ (Set.range u)) :
    ∃ (m : ℕ) (a : Fin m → I) (c : Fin m → ℝ), ∑ i, c i • u (a i) = x := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨1,fun _ => i,fun _ => 1,by simp⟩
  | zero => exact ⟨0,Fin.elim0,Fin.elim0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n,a,c,rfl⟩ := hx
    obtain ⟨m,b,d,rfl⟩ := hy
    exact ⟨n+m,Fin.append a b,Fin.append c d,by simp [Fin.sum_univ_add]⟩
  | smul c x _ hx =>
    obtain ⟨m,b,d,rfl⟩ := hx
    exact ⟨m,b,fun j => c * d j,by simp [Finset.smul_sum,mul_smul]⟩

theorem expansion (f : C(Group4,E)) (U : Group4) :
    ∃ (m : ℕ) (a : Fin m → DegreePair) (c : Fin m → ℝ), ∑ i, c i • orbit f (a i) = f U :=
  finite_sum _ (mem_span f U)

lemma translate (a b : Tuple n) (R U : Group4) :
    coordinate a b (R⁻¹ * U) = ∑ v, coordinate v a R * coordinate v b U := by
  change (∏ k, ((R⁻¹).val * U.val) (a k) (b k)) = _
  simp only [coe_inv,Matrix.mul_apply,transpose_apply,Fintype.prod_sum,Finset.prod_mul_distrib]
  rfl

theorem intertwine (f : C(Group4,E)) (a b : Tuple n) (R : Group4)
    (D : E →L[ℝ] E) (h : ∀ U, D (f U) = f (R * U)) :
    D (coefficient f a b) = ∑ v, coordinate v a R • coefficient f v b := by
  let g (U : Group4) := coordinate a b (R⁻¹ * U) • f U
  have hh : D (coefficient f a b) = ∫ U, g U ∂measure := by
    rw [coefficient,← D.integral_comp_comm (coefficient_int f a b),
      ← integral_mul_left_eq_self g R]
    exact integral_congr_ae (Eventually.of_forall fun U => by simp [g,h])
  have hc (U : Group4) : g U =
      ∑ v, coordinate v a R • (coordinate v b U • f U) := by
    simp [g,translate,Finset.sum_smul,mul_smul]
  rw [hh]
  simp_rw [hc]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun v _ =>
      integral_smul (coordinate v a R) (fun U => coordinate v b U • f U)
  exact fun v _ => (coefficient_int f v b).smul (coordinate v a R)

end TensorOS.Cartesian

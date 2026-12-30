module

public import TensorOS.OrthogonalHaar

@[expose] public section

/-!
# Moments against tensor coordinates determine continuous functions on O(4)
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

abbrev Tuple (n : ℕ) := Fin n → Fin 4

def coordinate (a b : Tuple n) : C(Group4,ℝ) :=
  ⟨fun R => ∏ k, R.val (a k) (b k),
    continuous_finsetProd _ fun _ _ => continuous_subtype_val.matrix_elem _ _⟩

lemma coordinate_mul (a b : Tuple n) (u v : Tuple m) :
    coordinate a b * coordinate u v = coordinate (Fin.append a u) (Fin.append b v) := by
  ext R
  simp [coordinate,Fin.prod_univ_add]

def monomials : Set C(Group4,ℝ) := {f | ∃ (n : ℕ) (a b : Tuple n), coordinate a b = f}
def polynomials := Submodule.span ℝ monomials

lemma one_mem : (1 : C(Group4,ℝ)) ∈ polynomials := by
  refine Submodule.subset_span ⟨0,Fin.elim0,Fin.elim0,?_⟩
  ext R
  simp [coordinate]

lemma mul_mem {f g : C(Group4,ℝ)} (hf : f ∈ polynomials) (hg : g ∈ polynomials) :
    f * g ∈ polynomials := by
  refine Submodule.span_induction₂ (p := fun f g _ _ => f * g ∈ polynomials)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨n,a,b,rfl⟩ ⟨m,u,v,rfl⟩
    rw [coordinate_mul]
    exact Submodule.subset_span ⟨_,_,_,rfl⟩
  · intro g _; simp
  · intro f _; simp
  · intro f g h _ _ _ p q
    rw [add_mul]
    exact polynomials.add_mem p q
  · intro f g h _ _ _ p q
    rw [mul_add]
    exact polynomials.add_mem p q
  · intro t f g _ _ p
    rw [smul_mul_assoc]
    exact polynomials.smul_mem t p
  intro t f g _ _ p
  rw [mul_smul_comm]
  exact polynomials.smul_mem t p

def algebra : Subalgebra ℝ C(Group4,ℝ) where
  carrier := polynomials
  mul_mem' := mul_mem
  one_mem' := one_mem
  add_mem' := polynomials.add_mem
  zero_mem' := polynomials.zero_mem
  algebraMap_mem' t := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact polynomials.smul_mem t one_mem

lemma separates : algebra.SeparatesPoints := by
  intro R U h
  obtain ⟨i,j,e⟩ : ∃ i j, R.val i j ≠ U.val i j := by
    by_contra! he
    exact h (Subtype.ext (Matrix.ext he))
  let f := coordinate (fun _ : Fin 1 => i) (fun _ => j)
  have hf : f ∈ polynomials := Submodule.subset_span ⟨_,_,_,rfl⟩
  exact ⟨f,⟨f,hf,rfl⟩,by simpa [f,coordinate] using e⟩

def functional : C(Group4,ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂measure
      map_add' := fun f g => integral_add (integrable f.continuous) (integrable g.continuous)
      map_smul' := fun c f => integral_const_mul c f }
    (measure.real univ) fun f => by
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm)

lemma moments {f : Group4 → ℝ} (hf : Continuous f)
    (h : ∀ (n : ℕ) (a b : Tuple n), (∫ R, coordinate a b R * f R ∂measure) = 0)
    (R : Group4) : f R = 0 := by
  let F : C(Group4,ℝ) := ⟨f,hf⟩
  have hv : ∀ g ∈ polynomials, functional (g * F) = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hm =>
      obtain ⟨n,a,b,rfl⟩ := hm
      exact h _ a b
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul,map_add,hx,hy,add_zero]
    | smul t g _ ht => rw [smul_mul_assoc,map_smul,ht,smul_zero]
  have he : F ∈ closure (algebra : Set C(Group4,ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints algebra separates F
  have hc : IsClosed {g | functional (g * F) = 0} := isClosed_eq (by fun_prop) continuous_const
  have hz : (∫ x, f x * f x ∂measure) = 0 := closure_minimal
    (show (algebra : Set C(Group4,ℝ)) ⊆ {g | functional (g * F) = 0} from fun x => hv x) hc he
  by_contra hR
  exact (integral_pos_of_integrable_nonneg_nonzero (hf.mul hf) (integrable (hf.mul hf))
    (fun x => mul_self_nonneg _) (mul_ne_zero hR hR)).ne' hz

end TensorOS.Cartesian

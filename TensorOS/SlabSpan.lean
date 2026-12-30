module

public import TensorOS.SlabTest

@[expose] public section

/-!
# Complex linear combinations of real one-site tests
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
open MeasureTheory Separated Metric
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

def span (n : ℕ) : Submodule ℂ (Test n) := Submodule.span ℂ (range (@Slab.test n))

def component (f : Site) (b : Bool) : Site :=
  SchwartzMap.postcompCLM
    (Complex.ofRealCLM.comp (if b then Complex.reCLM else Complex.imCLM)) f

def scalar (b : Bool) : ℂ := if b then 1 else Complex.I

lemma component_ne (f : Site) (b : Bool) {v : Point} (h : component f b v ≠ 0) :
    f v ≠ 0 := by
  intro he
  apply h
  rw [component,SchwartzMap.postcompCLM_apply,he,map_zero]

lemma component_real (f : Site) (b : Bool) (v : Point) : (component f b v).im = 0 := rfl

lemma split_scalar (f : Site) (v : Point) : f v = ∑ b, scalar b * component f b v := by
  rw [Fintype.sum_bool]
  change f v = 1 * ((f v).re : ℂ) + Complex.I * ((f v).im : ℂ)
  rw [one_mul,mul_comm,Complex.re_add_im]

lemma expand (f : Fin n → Site) :
    product f = ∑ t : Fin n → Bool,
      (∏ i, scalar (t i)) • product (fun i => component (f i) (t i)) := by
  apply SchwartzMap.ext
  intro x
  rw [product_apply,_root_.sum_apply]
  conv_lhs => arg 2; ext i; rw [split_scalar]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib,_root_.smul_apply,smul_eq_mul,product_apply]

lemma product_mem {f : Fin n → Site} (hf : ∀ i, HasCompactSupport ⇑(f i))
    {s : Window n} (h : s.contains f) : product f ∈ span n := by
  rw [expand]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
  have hp (i) : HasCompactSupport ⇑(component (f i) (t i)) := by
    exact (hf i).of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun _ hy => component_ne (f i) _ hy)
  let a : Slab n := ⟨s,fun i => component (f i) (t i),hp,fun _ _ => rfl,
    fun i v hv => h i v (component_ne _ _ hv)⟩
  exact Submodule.subset_span (mem_range_self a)

/-- Cutting by a real product supported on slabs takes all complex
products to the complex span of the real generators. -/
def mask (p : Slab n) : Test n →L[ℂ] Test n := SchwartzMap.smulLeftCLM ℂ ⇑p.test

lemma mask_apply (p : Slab n) (f : Test n) (x : Events n) :
    mask p f x = p.test x * f x := by
  exact SchwartzMap.smulLeftCLM_apply_apply
    ((product_compact p.f p.compact).hasTemperateGrowth p.test.smooth') f x

lemma mask_product (p : Slab n) (f : Fin n → Site) : mask p (product f) ∈ span n := by
  let g := fun i => SchwartzMap.smulLeftCLM ℂ ⇑(p.f i) (f i)
  have he i v : g i v = p.f i v * f i v :=
    SchwartzMap.smulLeftCLM_apply_apply
      ((p.compact i).hasTemperateGrowth (p.f i).smooth') _ _
  have hg : mask p (product f) = product g := by
    apply SchwartzMap.ext
    intro x
    simp only [mask_apply,Slab.test,product_apply,he,Finset.prod_mul_distrib]
  have hne (i v) (h : g i v ≠ 0) : p.f i v ≠ 0 := by rw [he] at h; exact left_ne_zero_of_mul h
  rw [hg]
  exact product_mem (fun i => (p.compact i).of_isClosed_subset (isClosed_tsupport _)
    (closure_mono (hne i))) (s := p.window) fun i v hv => p.inside i v (hne i v hv)

end TensorOS.CompactOS

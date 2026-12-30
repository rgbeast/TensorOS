module

public import TensorOS.SmallGrowth
public import TensorOS.RealSchedules

@[expose] public section

/-!
# Joint time shifts for blocks with a separate bound at each length
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Gaps.Blocks
open scoped Classical
variable {I A ι : Type} {K : PairKernel I} {δ : ℝ} {n : ℕ} (B : Blocks A K δ)

def BoundedWords : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin n → A) (t : Fin n → ℝ), Safe δ t →
    (∀ i, t i ≤ n*(2*δ+2)) → ‖B.value a t‖ ≤ C

theorem bounded (h : B.BoundedWords) : Newton.BoundedArity B.family := by
  intro n
  obtain ⟨C,hC,hc⟩ := h n
  refine ⟨C,hC,?_⟩
  rintro ι fi f ⟨_,fi',p,a,c,he,hu⟩ j
  obtain rfl := Subsingleton.elim fi fi'
  rw [hu,norm_mul,he,one_mul,Newton.gridValues,product]
  exact hc a _ (p.safe B.margin fun _ => Newton.sample_pos _) (p.bounded B.margin j)

variable [Fintype ι]

theorem qualitative (h : ReflectionKernel K) (hb : B.BoundedWords) (hn : 0 < n)
    (p : Marks ι n) (a : Fin n → A) :
    DifferentiableOn ℂ (Newton.joint (B.product p a)) (Newton.times ι) ∧
      ∀ t, Newton.positive t →
        Newton.joint (B.product p a) (Newton.asComplex t) = B.product p a t := by
  have hd := B.closed.holomorphic h (B.bounded hb) (B.member hn p a)
  refine ⟨hd,fun t ht => ?_⟩
  exact Newton.free_nodes ((B.axis p a).branches h) hd (Newton.extend_grid _)
    Finset.univ t ht (fun i hi => (hi (Finset.mem_univ i)).elim)

end Gaps.Blocks

end TensorOS

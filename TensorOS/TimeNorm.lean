module

public import TensorOS.FixedProjection

@[expose] public section

/-!
# A one-step bound on any total family closed under positive time shifts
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


namespace TensorOS.E2

open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
variable {s t μ : ℝ} (e : E2 S) (et : E1a S)

/-- A norm bound on the orthogonal complement of the vacuum. -/
def Suppression (s μ : ℝ) :=
  ∀ v, ‖e.residual et (s/2) v‖^2 ≤ Real.exp (-(s*μ)) * ‖e.residual et 0 v‖^2

lemma forward (hs : 0 ≤ s) (v : e.Space) (k : ℕ) :
    e.heat et (s/2) (e.residual et (k*s/2) v) =
      e.residual et (((k+1:ℕ):ℝ)*s/2) v := by
  have hz : s/2 + (k:ℝ)*s/2 = ((k+1:ℕ):ℝ)*s/2 := by push_cast; ring
  exact (e.heat_residual et (div_nonneg hs zero_le_two) (show 0 ≤ (k:ℝ)*s/2 by positivity) v).trans
    (congrArg (fun t => e.residual et t v) hz)

lemma balance (hs : 0 ≤ s) (v w : e.Space) (k : ℕ) :
    ⟪e.residual et (((k+1:ℕ):ℝ)*s/2) v,e.residual et (((k+1:ℕ):ℝ)*s/2) w⟫_ℂ =
    ⟪e.residual et (k*s/2) v,e.residual et (((k+2:ℕ):ℝ)*s/2) w⟫_ℂ := by
  let a := e.residual et (k*s/2) v
  let b := e.residual et (((k+1:ℕ):ℝ)*s/2) w
  refine (congrArg (fun z => ⟪z,b⟫_ℂ) (e.forward et hs v k).symm).trans ?_
  exact (e.heat_symmetric et (div_nonneg hs zero_le_two) a b).trans
    (congrArg (fun z => ⟪a,z⟫_ℂ) (e.forward et hs w (k+1)))

theorem long_bound {I : Type} {a : I → e.Space} (h : Last.Total a) (hs : 0 < s)
    (ht : ∀ i (k : ℕ), ‖e.residual et (k*s/2) (a i)‖^2 ≤
      Real.exp (-(s*μ))^k * ‖e.residual et 0 (a i)‖^2) :
    e.Suppression et s μ := by
  let d := Real.exp (-(s*μ))
  let x (i : I) (k : ℕ) := e.residual et (k*s/2) (a i)
  have hb (i : I) (k : ℕ) : ‖x i k‖^2 ≤ d^k * ‖x i 0‖^2 := by
    simpa only [x,Nat.cast_zero,zero_mul,zero_div] using ht i k
  intro v
  have hd : DenseRange (Finsupp.linearCombination ℂ a) := by
    change Dense (LinearMap.range (Finsupp.linearCombination ℂ a) : Set e.Space)
    rw [Finsupp.range_linearCombination]
    exact h
  refine hd.induction_on v (p := fun w =>
    ‖e.residual et (s/2) w‖^2 ≤ d * ‖e.residual et 0 w‖^2)
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro c
  have he := Hankel.combination x (Real.exp_pos _) (fun i j => e.balance et hs.le _ _) hb
    c.support c
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  simpa only [x,Nat.cast_zero,Nat.cast_one,zero_mul,zero_div,one_mul] using he

theorem total_step_iff {I : Type} {a : I → e.Space} (h : Last.Total a) (hs : 0 < s)
    (shift : ∀ i (k : ℕ), ∃ j, e.heat et (k*s/2) (a i) = a j) :
    e.Suppression et s μ ↔ ∀ i, ‖e.residual et (s/2) (a i)‖^2 ≤
      Real.exp (-(s*μ)) * ‖e.residual et 0 (a i)‖^2 := by
  refine ⟨fun g i => g (a i),fun g => e.long_bound et h hs ?_⟩
  intro i k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨j,hj⟩ := shift i k
    have hh := g j
    have ht : 0 ≤ (k:ℝ)*s/2 := by positivity
    rw [← hj,e.residual_heat et (by positivity) ht,e.residual_heat et le_rfl ht,
      zero_add,show s/2+k*s/2 = ((k+1:ℕ):ℝ)*s/2 by push_cast; ring] at hh
    rw [pow_succ' (Real.exp _) k,mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

theorem packet_step_iff (u : Normalized S) (hs : 0 < s) :
    e.Suppression et s μ ↔ GridGap S s μ := by
  have h : Last.Total e.vector := e.reflectionSpace.total
  rw [e.total_step_iff et h hs (fun a k => ⟨_,e.heat_vector et a (by positivity)⟩),
    gridGap_iff e hs μ]
  have hz (a : Packet r) :
      ‖e.residual et 0 (e.vector a)‖^2 = (connected S 0 a a).re :=
    by simpa only [zero_div] using e.residual_packet et u a le_rfl
  simp only [e.residual_packet et u _ hs.le,hz,DiagonalBound]

end TensorOS.E2

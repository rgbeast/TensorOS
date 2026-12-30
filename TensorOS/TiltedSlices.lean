module

public import TensorOS.TiltedClocks

@[expose] public section

/-!
# Tensor sums extend the real data on every tilted axis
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
open Sites
namespace View
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {G : Chronos.Family r}
  {q : ℝ} {x : Events n} {k : Fin n} {l : Fin 4}

def sectionValue (G : Chronos.Family r) (i : Fin n → Index r) (x : Events n)
    (q : ℝ) (k : Fin n) (l : Fin 4) (t : Slots n → ℝ) (z : ℂ) :=
  ∑ b : Indices i, tensorEntry (liftMat (turn q l)) i b *
    G (reindex i b) (rotated x q l t) (complexTime (rotated x q l t) k z)

theorem slice (ha : EuclideanCovariant A)
    (h : ∀ j : Fin n → Index r, Chronos.Trace (A j) (G j))
    (hx : x ∈ chronological n) (hl : move (turn q l) 0 x ∈ chronological n)
    (i : Fin n → Index r) (k : Fin n) :
    Cross.Slice (fun t => A i (localPoint x q t)) (k,l) := by
  refine ⟨sectionValue G i x q k l,?_,?_,?_⟩
  · let T (p : (Slots n → ℝ) × ℂ) :=
      (rotated x q l p.1,complexTime (rotated x q l p.1) k p.2)
    have hc : Continuous T := charts_cont x q k l
    have hu (b : Indices i) :
        ContinuousAt (uncurry (G (reindex i b))) (T (0,0)) :=
      (h _).continuous _ _ (clocks_zero hl k)
    exact tendsto_finsetSum (Finset.univ : Finset (Indices i)) (fun b _ =>
      ((hu b).tendsto.comp (hc.tendsto (0,0))).const_mul (tensorEntry (liftMat (turn q l)) i b))

  · filter_upwards [clocks_near hl k] with p hp
    unfold sectionValue
    exact DifferentiableAt.fun_sum fun b _ => (((h (reindex i b)).holomorphic _).differentiableAt
      ((Chronos.tube_open n).mem_nhds hp) |>.comp p.2 (clocks_diff _ _).differentiableAt).const_mul _
  have hm : Continuous (fun p : (Slots n → ℝ) × ℝ => (p.1,(p.2:ℂ))) :=
    continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  have ht : ∀ᶠ p : (Slots n → ℝ) × ℝ in 𝓝 (0,0),
      complexTime (rotated x q l p.1) k p.2 ∈ Chronos.tube n := by
    have ht : Tendsto (fun p : (Slots n → ℝ) × ℝ => (p.1,(p.2:ℂ))) (𝓝 (0,0)) (𝓝 (0,0)) :=
      by simpa using hm.tendsto (0,0)
    exact ht.eventually (clocks_near hl k)
  have hc : Continuous (fun p : (Slots n → ℝ) × ℝ => localPoint x q (p.1 + Cross.axis (k,l) p.2)) := by
    apply (local_cont x q).comp
    apply continuous_fst.add
    exact continuous_pi fun j => by
      by_cases hj : j = (k,l) <;> simp [Cross.axis,hj] <;> fun_prop
  have hh : localPoint x q (0 + Cross.axis (k,l) 0) ∈ chronological n := by
    have he : Cross.axis (k,l) 0 = 0 := by ext; simp [Cross.axis]
    simpa [he,localPoint] using hx
  filter_upwards [ht,hc.continuousAt.eventually ((chronological_open n).mem_nhds hh)] with p hp hp'
  rw [clocks_real,Chronos.real_tube] at hp
  have hu : move (turn q l) 0 (localPoint x q (p.1 + Cross.axis (k,l) p.2)) ∈ chronological n := by
    rw [← recover_rotated]
    intro j j' hj
    simp only [config_time]
    exact hp hj
  refine Eq.trans ?_ (ha _ (proper q l) 0 i _ hp' hu)
  rw [sectionValue,clocks_real]
  refine Finset.sum_congr rfl fun b _ => ?_
  erw [(h _).trace _ _ hp,recover_rotated]

end View

end TensorOS

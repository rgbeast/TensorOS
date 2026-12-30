module

public import TensorOS.ChartBounds
public import TensorOS.SiteGrowth

@[expose] public section

/-!
# Polynomial control of separated real points with arbitrary orders at different arities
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
open Local Sites

lemma Chart.patch_estimate (p : Chart n) (hn : 0 < n) (hd : 0 < d) (hu : d ≤ 1)
    (hy : ordered d (p.place x)) : Patch (p.place x) (d/2/8) (4*‖x‖ + 4*n) where
  width := by positivity
  small := by linarith
  large := by
    have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith [norm_nonneg x]
  bound i := ((norm_le_pi_norm _ _).trans (p.bound x)).trans
    (le_add_of_nonneg_right (by positivity))
  gaps j k hj := by linarith [hy j k hj]

theorem local_rate (u : Normalized S) (e : E1 S) (p : E2 S) (i : Fin n → Index r) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧
      ∀ (x : Events n) (d : ℝ), 0 < d → d ≤ 1 → ∀ P : Chart n,
        Chart.ordered d (P.place x) → ∀ b : Indices i,
        ‖recovered S (reindex i b ∘ P.perm) (P.place x)‖ ≤ C * (1 + 4*‖x‖ + d⁻¹)^N := by
  obtain rfl|hn := Nat.eq_zero_or_pos n
  · exact ⟨1,0,one_pos,fun _ _ _ _ _ _ _ => by simp [recovered]⟩
  let T := Set.range fun j => (i j).1
  have ht : T.Finite := Set.finite_range _
  have hi : ∀ j, i j ∈ components r T := fun j => Set.mem_range_self j
  obtain ⟨m,hm⟩ := (ht.image r).bddAbove
  obtain ⟨s,α,g⟩ := finite_window S (components.finite r ht) (2*n)
  obtain ⟨C,b,hC,hb⟩ := Sites.Parameters.arity.coefficient_bound
    Sites.Parameters.inverse_width Sites.Parameters.width Sites.Parameters.radius α 1 0 s m
  refine ⟨(C*(n*2:ℝ)^b)^n,b*n,by positivity,fun x d hd hu P hy j => ?_⟩
  let a : Parameters := ⟨n,4*‖x‖,d/2,hn,by positivity,by positivity,by linarith⟩
  have hj : ∀ k, (reindex i j ∘ P.perm) k ∈ components r T :=
    fun k => components.reindexed hi j (P.perm k)
  apply (g.point_bound u e p (p := m) (fun t h => hm (mem_image_of_mem r h)) hn
    (P.patch_estimate hn hd hu hy) hj).trans
  apply (pow_le_pow_left₀ (hb a).1 (hb a).2 n).trans
  rw [pow_mul,← mul_pow,mul_assoc,← mul_pow,mul_assoc (n:ℝ)]
  have he : Sites.Parameters.weight.size a ≤ n*(2*(1+4*‖x‖+d⁻¹)) := by
    change (n:ℝ)*Sites.size (4*‖x‖) (d/2) ≤ _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [Sites.size,inv_div,div_eq_mul_inv]
    linarith [norm_nonneg x]
  have hh := Sites.Parameters.weight.nonneg a
  gcongr

theorem fromOrdered_moderate (u : Normalized S) (e : E1 S) (p : E2 S) (s : E3 S)
    (i : Fin n → Index r) : Moderate (fromOrdered (recovered S) i) := by
  obtain ⟨C,N,hC,he⟩ := local_rate u e p i
  exact moderate_of_estimate i (fromOrdered_cont (p.ordered u e) e s i)
    (fun P => fromOrdered_chart (p.ordered u e) e s P i) hC he

end Separated

end TensorOS

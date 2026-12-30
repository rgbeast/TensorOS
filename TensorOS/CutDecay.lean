module

public import TensorOS.CutForms

@[expose] public section

/-!
# A quantitative estimate in the frequency dual to a cut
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
namespace Local
open TensorOS.Oscillation
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}

def raw (α β γ w R V d : ℝ) (s n M : ℕ) :=
  let L := budget w (2*n*s+M) n
  amplitude^n * cost α β γ (17*R+4*w+1) (2*(L+V)) s (2*n) ^ (2*n) * price L d M ^ M

lemma raw_nonneg (hw : 0 < w) (hr : 1 ≤ R) (hv : 0 ≤ B) (hd : 0 < d) :
    0 ≤ raw α β γ w R B d s n M := by
  have ha := amplitude_one
  have hl := budget_one hw (2*n*s+M) n
  have hp := price_pos hl hd M
  unfold raw cost
  dsimp
  positivity

theorem Shape.cut_bound (p : Shape w) (hw : 0 < w) (hr : 1 ≤ R)
    (g : WindowGrowth S Λ (2*(k+m)) s α β γ) (unit : Normalized S) (et : E1a S) (e : E2 S)
    (hn : 0 < k+m) (hm : 0 < M) (hd : 0 < d) (ht : M*d < τ)
    {y : Events (k+m)} (hx : Ready (first k m y) w R)
    (hy : Ready (second k m y - advance m τ) w R)
    (i : Fin (k+m) → Index r) (hi : ∀ j, i j ∈ Λ)
    {ξ : Phase (k+m)} (hξ : Pure ξ) (hB : ‖ξ‖ ≤ B) (f : ZeroTest (k+m))
    (c : ℂ) (hc : ‖c‖ = 1) (hf : ∀ z, f.val z = c * (Complex.exp (ξ z) * p.probe y z)) :
    ‖S i f‖ * (1 + ‖rpart k m ξ (advance m 1)‖)^M ≤ raw α β γ w R B d s (k+m) M := by
  let N := 2*(k+m)*s+M
  have ha := p.reflected.controlled hw hr hx (i := initial k m i)
    (fun _ => hi _) (part_re k m ξ hξ).1 (Nat.le_add_right k m) N ((part_norm k m ξ).1.trans hB)
  have hb := p.controlled hw hr hy (i := tail k m i)
    (fun _ => hi _) (part_re k m ξ hξ).2 (Nat.le_add_left m k) N ((part_norm k m ξ).2.trans hB)
  have ht' : 0 < τ := lt_trans (by positivity) ht
  rw [p.pairing_norm hw i hx hy hξ S ht' f c hc hf,← Complex.abs_im_eq_norm.mpr
    ((part_re k m ξ hξ).2 (advance m 1))]
  unfold raw
  rw [pow_add amplitude]
  exact TensorOS.Oscillation.seam g unit et e hn (by positivity) (budget_one hw _ _) hm hd ht ha hb

end Local

end TensorOS

module

public import TensorOS.TimeSector
public import TensorOS.PacketGap
public import TensorOS.PacketGrid

@[expose] public section

/-!
# A diagonal test of clustering with a fixed time spacing

Only one small value for each tolerance and each individual packet is
asked for. There is no rate and no simultaneous cutoff across packets.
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
open scoped InnerProductSpace
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}
variable {s t μ : ℝ}

def TimeSmall (S : Distributions r) (s : ℝ) : Prop :=
  ∀ a : Packet r, PacketGrid.selected a → ∀ j : ℕ, ∃ k : ℕ,
    (connected S (k*s) a a).re < 1 / ((j:ℝ)+1)

theorem E4.time_decay (c : E4 S) (u : Normalized S) (v : E1 S) (e : E2 S) (p : E3 S)
    (a b : Packet r) {t : ℕ → ℝ} (hs : ∀ k, 0 ≤ t k) (ht : Tendsto t atTop atTop) :
    Tendsto (fun k => connected S (t k) a b) atTop (𝓝 0) := by
  let i := a.labels ∘ Fin.rev
  let l : ℕ → ZeroTest (a.size+b.size) := fun k => a.pair (b.later (t k) (hs k))
  have ha (k : ℕ) : Reverse.Compatible (leftTest a) b.zeroTest (time (t k)) (l k) := by
    refine Reverse.compatible_of_product (n := a.size) (m := b.size)
      (b.later (t k) (hs k)).zeroTest (fun _ => rfl) (l k) ?_
    intro x
    change reflectedProduct a.test (shiftTest (time (t k)) b.test) x = _
    rw [reflected_apply,leftTest_apply]
    rfl
  have hl : Tendsto (fun k => S (Fin.append i b.labels) (l k)) atTop
      (𝓝 (S i (leftTest a) * mean S b)) :=
    Reverse.time_limit (c.sectors u v e p) i b.labels hs ht ha
  have hv := hl.const_mul (parity a.labels)
  dsimp only [i] at hv
  rw [← mul_assoc,e.left_mean] at hv
  have hw := hv.sub_const (conj (mean S a) * mean S b)
  rw [sub_self] at hw
  apply hw.congr'
  filter_upwards with k
  rw [connected,gap_eq S a b (hs k)]
  have he : a.word (b.later (t k) (hs k)) = Fin.append (a.labels ∘ Fin.rev) b.labels :=
    join_order _ _ _
  exact congrArg (fun z => parity a.labels * z - conj (mean S a) * mean S b)
    (congrArg (fun j => S j (l k)) he.symm)

theorem E4.small (c : E4 S) (u : Normalized S) (v : E1 S) (e : E2 S) (p : E3 S)
    (hs : 0 < s) : TimeSmall S s := by
  intro a _ j
  have hε : 0 < 1 / ((j:ℝ)+1) := by positivity
  have ht : Tendsto (fun k : ℕ => (k:ℝ)*s) atTop atTop := by
    refine tendsto_atTop.2 fun R => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (R/s))] with k hk
    exact (div_le_iff₀ hs).mp hk
  have hh := Complex.continuous_re.continuousAt.tendsto.comp
    (c.time_decay u v e p a a (fun k => mul_nonneg (Nat.cast_nonneg _) hs.le) ht)
  exact (hh.eventually (gt_mem_nhds hε)).exists

end TensorOS

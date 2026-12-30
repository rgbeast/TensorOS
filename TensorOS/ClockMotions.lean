module

public import TensorOS.HolomorphicStates

@[expose] public section

/-!
# Complex time translations and real spatial translations before a boundary estimate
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
namespace Chronos
open Sites
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
    {n m : ℕ} {z : Fin n → ℂ} {x : Events n}

def move (v : ℂ) (z : Fin n → ℂ) := fun k => z k + v

lemma move_mem {v : ℂ} (hz : z ∈ tube n) : move v z ∈ tube n := by
  intro i j hij
  simpa [move] using hz hij

theorem move_invariant (A : Schwinger r) (i : Fin n → Index r)
    (x : Events n) (z : Fin n → ℂ) (v : ℂ) :
    extension A i x (move v z) = extension A i x z := by
  cases n with
  | zero => rfl
  | succ n =>
    have he : inc (move v z) = inc z := funext fun j => by simp [move,inc]
    change combined A i x (move v z) = combined A i x z
    unfold combined localValue admitted gaps
    rw [he]

theorem spatial_invariant (h : OrderedDensity S A) (et : E1a S) (e : E2 S)
    (i : Fin n → Index r) (x : Events n) (hz : z ∈ tube n) (v : Point) :
    extension A i (fun k => x k + v) z = extension A i x z := by
  have hg := qualitative h et e i
  refine identity (hg.holomorphic _) (hg.holomorphic _) ?_ hz
  intro t ht
  have hm : config x t ∈ chronological n := by simpa [chronological] using ht
  have he : config (fun k => x k+v) t = config x t + fun _ => spatial v := by
    funext k
    simp only [config,spatial,Pi.add_apply,time_add]
    abel
  rw [hg.trace _ _ ht,hg.trace _ _ ht,he,h.translate et i hm]

lemma zero_times (A : Schwinger r) (i : Fin 0 → Index r)
    (x : Events 0) (z : Fin 0 → ℂ) : extension A i x z = A i 0 := rfl

lemma length_cast (G : Family r) (i : Fin n → Index r) (j : Fin m → Index r)
    (x : Events n) (y : Events m) (z : Fin n → ℂ) (w : Fin m → ℂ) (hn : n = m)
    (hi : ∀ k, i k = j (Fin.cast hn k)) (hx : ∀ k, x k = y (Fin.cast hn k))
    (hz : ∀ k, z k = w (Fin.cast hn k)) : G i x z = G j y w := by
  subst m
  rw [show i = j from funext hi,show x = y from funext hx,show z = w from funext hz]

end Chronos

end TensorOS

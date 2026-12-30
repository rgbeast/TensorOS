module

public import TensorOS.DiskStability
public import TensorOS.Localization

@[expose] public section

/-!
# A single compact packet for a signed finite Gram matrix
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
namespace Sampling
open Metric
open MeasureTheory
open scoped InnerProductSpace NNReal
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
    {n m : ℕ} {x : Events n} {y : Events m} {δ : ℝ}

structure LocalTest (n : ℕ) where
  f : Test n
  compact : HasCompactSupport ⇑f
  inside : tsupport ⇑f ⊆ positiveTimes n

def LocalTest.packet (i : Fin n → Index r) (p : LocalTest n) : Packet r :=
  ⟨n,i,p.f,p.inside⟩

def mix (p : ℕ → LocalTest n) (c : ℕ → ℂ) (N : ℕ) : LocalTest n where
  f := ∑ j ∈ Finset.range N, c j • (p j).f
  compact := by
    induction N with
    | zero => simp; exact HasCompactSupport.zero
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact ih.add ((p N).compact.smul_left (f := fun _ => c N))
  inside := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact (tsupport_add _ _).trans (union_subset ih
        ((tsupport_smul_subset_right (fun _ => c N) _).trans (p N).inside))

lemma mix_apply (p : ℕ → LocalTest n) (c : ℕ → ℂ) (N : ℕ) (x : Events n) :
    (mix p c N).f x = ∑ j ∈ Finset.range N, c j * (p j).f x := by
  rw [mix,_root_.sum_apply]
  rfl

def paired (i : Fin n → Index r) (p q : LocalTest n) : ZeroTest (n+n) :=
  (LocalTest.packet i p).pair (LocalTest.packet i q)

theorem mix_pair (p : ℕ → LocalTest n) (c : ℕ → ℂ) (N : ℕ) (i : Fin n → Index r) :
    paired i (mix p c N) (mix p c N) = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      (conj (c j) * c k) • paired i (p j) (p k) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro u
  simp only [Submodule.coe_sum,Submodule.coe_smul,
    _root_.sum_apply,_root_.smul_apply,smul_eq_mul,paired,Packet.pair,LocalTest.packet,reflected_apply,
    mix_apply,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem mix_gram (S : Distributions r) (i : Fin n → Index r) (p : ℕ → LocalTest n)
    (z : ℂ) (N : ℕ) :
    let q := LocalTest.packet i (mix p (DiskGram.coefficient z N) N)
    reflectedForm S q q =
      DiskGram.quadratic (fun j k => reflectedForm S (LocalTest.packet i (p j))
        (LocalTest.packet i (p k))) z N := by
  let c := DiskGram.coefficient z N
  change parity i * S (joined i i) (paired i (mix p c N) (mix p c N)) = _
  rw [mix_pair]
  simp only [DiskGram.quadratic,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [c,paired,reflectedForm,Packet.word,LocalTest.packet]
  ring_nf
  rfl

end Sampling

end TensorOS

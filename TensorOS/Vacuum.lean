module

public import TensorOS.SpatialTranslations

@[expose] public section

/-!
# The empty packet and one-sided functionals

Hermitian symmetry of the reflected form identifies the left insertion
as the conjugate of the right insertion. This is precisely where the
time-index sign of a test word enters the cluster limit.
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
open JointVacuum (join_order)
open MeasureTheory
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {F : AnalyticData.Family r}

def unitTest : Test 0 :=
  (HasCompactSupport.of_compactSpace (fun _ : Events 0 => (1:ℂ))).toSchwartzMap contDiff_const

def emptyPacket (r : Tag → ℕ) : Packet r :=
  ⟨0,Fin.elim0,unitTest,fun _ _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩

def Normalized (S : Distributions r) :=
  ∀ (i : Fin 0 → Index r) (f : ZeroTest 0), S i f = f.val 0

lemma density_zero (h : OrderedDensity S A) (e : Normalized S) (i : Fin 0 → Index r) :
    A i 0 = 1 := by
  have hs : tsupport ⇑unitTest ⊆ chronological 0 := fun _ _ j => Fin.elim0 j
  have hm := h.pairing i (emptyPacket r).zeroTest
    (HasCompactSupport.of_compactSpace _) hs
  replace hm := (e i (emptyPacket r).zeroTest).symm.trans hm
  change 1 = ∫ x, A i x * (1 : ℂ) at hm
  have he : (fun x => A i x * 1) = fun _ => A i 0 :=
    funext fun x => by rw [mul_one, Subsingleton.elim x 0]
  rw [he, Measure.volume_pi_eq_dirac (x := (0 : Events 0)), integral_dirac] at hm
  exact hm.symm

lemma Matches.normalized (h : Matches S F) (hf : Holomorphic F) (e : Normalized S) :
    AnalyticData.Normalized F := by
  intro i
  have h0 : wick (0 : Events 0) = 0 := Subsingleton.elim _ _
  simpa only [euclideanTrace, h0, factors, Finset.prod_of_isEmpty, one_mul] using
    density_zero (h.density hf) e i

theorem distribution_congr {m : ℕ} (S : Distributions r) (i : Fin n → Index r)
    (j : Fin m → Index r) (f : ZeroTest n) (g : ZeroTest m) (e : n = m)
    (hi : ∀ k, i k = j (Fin.cast e k))
    (hg : ∀ x : Events n, f.val x = g.val (x ∘ Fin.cast e.symm)) : S i f = S j g := by
  subst m
  have hfg : f = g := Subtype.ext (SchwartzMap.ext fun x => hg x)
  have hij : i = j := funext hi
  rw [hfg, hij]

lemma empty_left (S : Distributions r) (a : Packet r) :
    reflectedForm S (emptyPacket r) a = mean S a := by
  have he : parity (emptyPacket r).labels = 1 :=
    by simp only [parity,emptyPacket, Finset.prod_of_isEmpty]
  rw [reflectedForm, he, one_mul]
  refine distribution_congr (n := 0 + a.size) S _ a.labels _ a.zeroTest (Nat.zero_add a.size) ?_ ?_
  · intro k
    change (Lists.Cut.atLength 0 a.size).join (Fin.elim0 : Fin 0 → Index r) a.labels k = _
    rw [join_order]
    cases k using Fin.addCases with
    | left j => exact Fin.elim0 j
    | right j =>
      rw [Fin.append_right]
      congr 1
      exact Fin.ext (by simp)
  · intro x
    change reflectedProduct unitTest a.test x = a.test _
    rw [reflected_apply]
    change conj (1:ℂ) * a.test (second 0 a.size x) = _
    rw [map_one, one_mul]
    apply congrArg a.test
    funext k
    exact congrArg x (Fin.ext (by simp))

def leftTest (a : Packet r) : ZeroTest a.size := a.pair (emptyPacket r)

lemma leftTest_apply (a : Packet r) (x : Events a.size) :
    (leftTest a).val x = conj (a.test (fun i => reflect (x i.rev))) := by
  change reflectedProduct a.test unitTest x = _
  rw [reflected_apply]
  exact mul_one _

lemma empty_right (S : Distributions r) (a : Packet r) :
    reflectedForm S a (emptyPacket r) =
      parity a.labels * S (a.labels ∘ Fin.rev) (leftTest a) := by
  have he : a.word (emptyPacket r) = a.labels ∘ Fin.rev := by
    change (Lists.Cut.atLength a.size 0).join a.labels (Fin.elim0 : Fin 0 → Index r) = _
    rw [join_order]
    funext k
    exact Fin.append_left _ _ k
  rw [reflectedForm,he]
  rfl

lemma E2.left_mean (e : E2 S) (a : Packet r) :
    parity a.labels * S (a.labels ∘ Fin.rev) (leftTest a) = conj (mean S a) := by
  rw [← empty_right,← empty_left S a,e.hermitian]

end TensorOS

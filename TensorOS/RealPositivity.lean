module

public import TensorOS.Permutations
public import TensorOS.Packets

@[expose] public section

/-!
# Reality and reflection positivity in real-part form

The OS-I reality axiom contains a minus sign for each Euclidean time
index. Together with permutation symmetry it supplies Hermiticity, so
positivity may be imposed just on the real part of each quadratic form.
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
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {m : ℕ}

/-- Time reflection on configurations, with no change in list order. -/
def theta (x : Events n) : Events n := reflect ∘ x

lemma theta_twice (x : Events n) : theta (theta x) = x :=
  funext fun _ => reflect_twice _

def Reality (S : Distributions r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (f g : ZeroTest n),
    (∀ x, g.val x = conj (f.val (theta x))) → conj (S i f) = parity i * S i g

def RealE2 (S : Distributions r) : Prop :=
  ∀ {I : Type} (s : Finset I) (a : I → Packet r) (c : I → ℂ),
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * reflectedForm S (a i) (a j)).re

theorem E2.real (h : E2 S) : RealE2 S := by
  intro I s a c
  obtain ⟨b,hb,he⟩ := h s a c
  rw [he,Complex.ofReal_re]
  exact hb

lemma Reality.permuted (h : Reality S) (e : E3 S) (i : Fin n → Index r) (j : Fin m → Index r)
    (f : ZeroTest n) (g : ZeroTest m) (σ : Fin n ≃ Fin m)
    (hs : ∀ x ∈ tsupport ⇑g.val, Injective x)
    (he : ∀ k, j (σ k) = i k)
    (hg : ∀ x, g.val x = conj (f.val (theta (x ∘ σ)))) :
    conj (S i f) = parity i * S j g := by
  have hc : n = m := Fin.equiv_iff_eq.mp ⟨σ⟩
  subst m
  have hp : tsupport ⇑(permTest σ g.val) ⊆ {x | Injective x} :=
    permTest_support σ (fun _ hx => (hs _ hx).comp σ.injective)
  let b : ZeroTest n := ⟨permTest σ g.val,flat_off fun _ hx => hp hx⟩
  have hb := e j σ g b (fun _ => rfl)
  rw [show j ∘ σ = i from funext he] at hb
  rw [← hb]
  apply h
  intro x
  change g.val (x ∘ σ.symm) = _
  rw [hg,show (x ∘ σ.symm) ∘ σ = x from funext fun k => by simp]

def swapReflected (n m : ℕ) : Fin (n+m) ≃ Fin (m+n) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr Fin.revPerm Fin.revPerm).trans
    ((Equiv.sumComm _ _).trans finSumFinEquiv))

lemma swapReflected_left (i : Fin n) :
    swapReflected n m (Fin.castAdd m i) = Fin.natAdd m i.rev := by
  simp [swapReflected]

lemma swapReflected_right (i : Fin m) :
    swapReflected n m (Fin.natAdd n i) = Fin.castAdd n i.rev := by
  simp [swapReflected]

lemma parity_joined (i : Fin n → Index r) (j : Fin m → Index r) :
    parity (joined i j) = parity i * parity j := by
  let q (a : Index r) := ∏ l, signIndex (a.2 l)
  change (∏ k, (q ∘ (Lists.Cut.atLength n m).join i j) k) = _
  rw [Lists.Cut.join_map,Lists.Cut.prod_join]
  rfl

lemma Reality.hermitian (h : Reality S) (e : E3 S) (a b : Packet r) :
    conj (reflectedForm S a b) = reflectedForm S b a := by
  have hp := h.permuted e (a.word b) (b.word a) (a.pair b) (b.pair a)
    (swapReflected _ _) (fun _ hx => chronological_injective (b.ordered a hx))
  have hw : ∀ k, b.word a (swapReflected _ _ k) = a.word b k := by
    intro k
    cases k using Fin.addCases <;>
      simp [Packet.word,joined,JointVacuum.join_order,swapReflected_left,swapReflected_right]
  have hg (x : Events (b.size+a.size)) :
      (b.pair a).val x = conj ((a.pair b).val (theta (x ∘ swapReflected _ _))) := by
    let y := theta (x ∘ swapReflected a.size b.size)
    have h₁ : first a.size b.size y = second b.size a.size x := by
      funext k
      simp [y,first,theta,second,swapReflected_left]
    have h₂ : second a.size b.size y = first b.size a.size x := by
      funext k
      simp [y,second,theta,first,swapReflected_right]
    change reflectedProduct b.test a.test x = conj (reflectedProduct a.test b.test y)
    rw [reflected_apply,reflected_apply,h₁,h₂,map_mul,starRingEnd_self_apply,mul_comm]
  rw [reflectedForm,reflectedForm,map_mul,parity_conj,hp hw hg,
    show parity (a.word b) = _ from parity_joined a.labels b.labels]
  simp only [← mul_assoc,parity_sq,one_mul]

theorem RealE2.matrix (h : RealE2 S) (hr : Reality S) (e : E3 S) : E2 S := by
  intro I s a c
  refine ⟨_,h s a c,Complex.ext rfl ?_⟩
  rw [Complex.ofReal_im]
  apply Complex.conj_eq_iff_im.mp
  simp only [map_sum,map_mul,starRingEnd_self_apply,hr.hermitian e]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg (· * _) (mul_comm _ _)

end TensorOS

module

public import TensorOS.Orbit

@[expose] public section

/-!
# Ordered Euclidean values and finite tensor weights

A Euclidean time index contributes one factor of i. This convention
matches the action on polarizations in TensorWightman.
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
open Wightman.Multiplet (multiplier phase phase_ne)
open Complex (I)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}

abbrev Schwinger (r : Tag → ℕ) := ∀ {n : ℕ}, (Fin n → Index r) → Events n → ℂ

def chronological (n : ℕ) : Set (Events n) := {x | StrictMono (fun i => x i 0)}

def wick (x : Events n) : ComplexPoints n := fun k i => multiplier i * (x k i : ℂ)

lemma wick_asFour (x : Events n) : wick x = Forward.wick (Forward.asFour n x) := by
  funext k
  rw [Forward.wick_apply]
  funext i
  fin_cases i <;> simp [wick, multiplier, Forward.wickPoint] <;> rfl

lemma wick_mem {x : Events n} : wick x ∈ domain (afterFirst n) ↔ x ∈ chronological n := by
  rw [wick_asFour]
  refine ⟨?_, fun h => Forward.wick_ordered (x := Forward.asFour n x) h⟩
  cases n with
  | zero => exact fun _ i => Fin.elim0 i
  | succ n =>
    intro h
    change Multi.ordered (Forward.asFour (n + 1) x)
    rw [Multi.ordered, Fin.strictMono_iff_lt_succ]
    intro i
    have hi := h i.succ (by simp [afterFirst])
    rw [Forward.wick_margin, Multi.delta_first, Multi.gaps_succ, Prod.fst_sub, sub_pos] at hi
    exact hi

lemma wick_continuous (n : ℕ) : Continuous (@wick n) := by
  unfold wick
  fun_prop

lemma chronological_open (n : ℕ) : IsOpen (chronological n) := by
  have e : chronological n = wick ⁻¹' domain (afterFirst n) := Set.ext fun _ => wick_mem.symm
  rw [e]
  exact (Forward.domain_open _).preimage (wick_continuous n)

lemma chronological_injective {x : Events n} (h : x ∈ chronological n) : Injective x :=
  fun _ _ e => StrictMono.injective (show StrictMono (fun k => x k 0) from h)
    (congrFun e 0)

/-- A local identity on every ordered Euclidean configuration determines
a holomorphic function throughout the open difference tube. -/
theorem wick_unique {G H : ComplexPoints n → ℂ}
    (h : DifferentiableOn ℂ G (domain (afterFirst n)))
    (k : DifferentiableOn ℂ H (domain (afterFirst n)))
    (he : ∀ x ∈ chronological n, G (wick x) = H (wick x)) :
    EqOn G H (domain (afterFirst n)) := by
  obtain ⟨a,ha⟩ := JointVacuum.chamber_nonempty n
  have hm := Forward.wick_domain ha (afterFirst n)
  apply Forward.wick_unique h k hm
  filter_upwards [((Forward.domain_open (afterFirst n)).preimage
    (Forward.wick_continuous n)).eventually_mem (x := a) hm] with y hy
  have e : wick ((Forward.asFour n).symm y) = Forward.wick y := by
    rw [wick_asFour, ContinuousLinearEquiv.apply_symm_apply]
  change G (Forward.wick y) = H (Forward.wick y)
  rw [← e]
  exact he _ (wick_mem.mp (by rw [e]; exact hy))

def factors (i : Fin n → Index r) : ℂ := ∏ k, phase (i k)

lemma factors_ne (i : Fin n → Index r) : factors i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => phase_ne _

def tensorEntry (A : CMat) (i : Fin n → Index r) (b : Indices i) : ℂ :=
  ∏ k, ∏ l, A (b k l) ((i k).2 l)

lemma tensorEntry_frame (g : Frame) (i : Fin n → Index r) (b : Indices i) :
    tensorEntry (liftMat (matrix g.lin)) i b =
      ∏ k, TensorLabels.coefficient (i k) (b k) g.lin := by
  refine Finset.prod_congr rfl fun k _ => ?_
  change _ = ∏ l, TensorLabels.vector g.lin (unitVec ((i k).2 l)) (b k l)
  simp only [vector_entry, liftMat_apply]

lemma Orbit.entry_imag (p : Orbit) (s : ℝ) (i : Fin n → Index r) (b : Indices i) :
    factors i * tensorEntry (p.linear (s * I)) i b =
      tensorEntry (liftMat (p.rotation s)) i b * factors (reindex i b) := by
  unfold factors tensorEntry
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  unfold Wightman.Multiplet.phase ComponentData.reindex
  dsimp only
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [mul_comm, p.linear_imag, mul_comm, liftMat_apply]

def euclideanTrace (F : AnalyticData.Family r) : Schwinger r :=
  fun i x => factors i * F i (wick x)

def Holomorphic (F : AnalyticData.Family r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r), DifferentiableOn ℂ (F i) (domain (afterFirst n))

theorem Holomorphic.unique {F G : AnalyticData.Family r} (h : Holomorphic F) (k : Holomorphic G)
    (e : ∀ {n : ℕ} (i : Fin n → Index r) (x : Events n), x ∈ chronological n →
      euclideanTrace F i x = euclideanTrace G i x) (i : Fin n → Index r) :
    EqOn (F i) (G i) (domain (afterFirst n)) :=
  wick_unique (h i) (k i) fun x hx => mul_left_cancel₀ (factors_ne i) (e i x hx)

end TensorOS

module

public import TensorOS.PointHankel

@[expose] public section

/-!
# The real reflection law for scheduled point insertions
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
open Gaps
open JointVacuum (join_order)
namespace Sites
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {A : Schwinger r} {a b : Word r}
variable {δ : ℝ}

def spatial (x : Point) := x - time (x 0)

@[simp] lemma spatial_zero (x : Point) : spatial x 0 = 0 := by simp [spatial]

@[simp] lemma reflect_spatial (x : Point) : reflect (spatial x) = spatial x := by
  funext i
  change (if i = 0 then -spatial x i else spatial x i) = _
  split
  · subst i; simp
  · rfl

lemma spatial_bound (x : Point) : ‖spatial x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  by_cases h : i = 0
  · simp [h]
  simpa [spatial,time,h] using norm_le_pi_norm x i

def config (x : Events n) (t : Fin n → ℝ) : Events n :=
  fun i => spatial (x i) + time (t i)

@[simp] lemma config_time (x : Events n) (t : Fin n → ℝ) (i : Fin n) :
    config x t i 0 = t i := by simp [config]

@[simp] lemma config_original (x : Events n) : config x (fun i => x i 0) = x := by
  funext i; simp [config,spatial]

lemma positive (hd : 0 < δ) (x : Events n) {t : Fin n → ℝ} (ht : Safe δ t) :
    config x t ∈ positiveTimes n := by
  refine ⟨?_,fun i => by rw [config_time]; exact hd.trans_le (ht.1 i)⟩
  intro i j hij
  change config x t i 0 < config x t j 0
  rw [config_time,config_time]
  linarith [ht.2 i j hij]

abbrev Letter (r : Tag → ℕ) := Index r × Point

def value (A : Schwinger r) (a : Fin n → Letter r) (t : Fin n → ℝ) :=
  A (Prod.fst ∘ a) (config (Prod.snd ∘ a) t)

def state (hd : 0 < δ) (a : Fin n → Letter r) (t : Fin n → ℝ) (ht : Safe δ t) : Word r :=
  ⟨n,Prod.fst ∘ a,config (Prod.snd ∘ a) t,positive hd _ ht⟩

lemma arrange_config (x : Events n) (y : Events m) (t : Fin n → ℝ) (u : Fin m → ℝ)
    (c z : ℝ) :
    config (joined x y) (arrange t u c z) =
    glue (config x t) (config y u + Oscillation.advance m z) + (fun _ => time c) := by
  funext i
  cases i using Fin.addCases <;>
    simp [config,joined,join_order,arrange,glue,time_sub,time_add,Oscillation.advance] <;> abel

lemma law (h : OrderedDensity S A) (et : E1a S) (hd : 0 < δ)
    (a : Fin n → Letter r) (b : Fin m → Letter r) (x : Fin n → ℝ) (y : Fin m → ℝ)
    (hx : Safe δ x) (hy : Safe δ y) (c z : ℝ) (hz : 0 ≤ z) :
    value A (joined a b) (arrange x y c z) =
      parity (Prod.fst ∘ a) * pointGap A (state hd a x hx) (state hd b y hy) z := by
  rw [value,joined,Lists.Cut.join_map,Lists.Cut.join_map]
  have hm := glue_ordered (state hd a x hx).positive ((state hd b y hy).later z hz).positive
  rw [← joined,← joined,arrange_config (Prod.snd ∘ a) (Prod.snd ∘ b)]
  change A (joined _ _) _ = parity (Prod.fst ∘ a) *
    (parity (Prod.fst ∘ a) * A (joined (Prod.fst ∘ a) (Prod.fst ∘ b))
      (glue (config (Prod.snd ∘ a) x) (config (Prod.snd ∘ b) y + Oscillation.advance m z)))
  rw [← mul_assoc,parity_sq,one_mul]
  exact h.translate et _ hm _

def allowed (Λ : Set (Index r)) (R : ℝ) := {a : Letter r | a.1 ∈ Λ ∧ ‖a.2‖ ≤ R}

def blocks (h : OrderedDensity S A) (et : E1a S) (hd : 0 < δ) (Λ : Set (Index r)) (R : ℝ) :
    Blocks (allowed Λ R) (pointGap A) δ where
  margin := hd
  dual := id
  involutive _ := rfl
  phase a := parity (fun i => (a i).val.1)
  unit _ := parity_norm _
  value a := value A (Subtype.val ∘ a)
  state a := state hd (Subtype.val ∘ a)
  law a b x y hx hy c z hz := by
    rw [id_comp,joined,Lists.Cut.join_map]
    exact law h et hd _ _ _ _ hx hy _ _ hz

end Sites

end TensorOS

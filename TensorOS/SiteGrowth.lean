module

public import TensorOS.PointBlocks
public import TensorOS.OrderedRecovery
public import TensorOS.UniformCosts

@[expose] public section

/-!
# Arity-linear logarithmic growth of real point values

Both the inverse time margin and the spatial radius are tracked. The
exponent in the arity bound is independent of these two parameters.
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
open Gaps Local
namespace Sites
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {A : Schwinger r} {a b : Word r}
variable {δ : ℝ} {p : ℕ} {T : Set Tag}

def size (R δ : ℝ) := 1+R+δ⁻¹

lemma size_one (hr : 0 ≤ R) (hd : 0 < δ) : 1 ≤ size R δ := by
  unfold size
  linarith [inv_pos.mpr hd]

structure Parameters where
  n : ℕ
  R : ℝ
  δ : ℝ
  hn : 0 < n
  hr : 0 ≤ R
  hd : 0 < δ
  hu : δ ≤ 1

namespace Parameters
variable (x : Parameters)

lemma one : (1:ℝ) ≤ x.n := by exact_mod_cast x.hn

def weight : Scale Parameters where
  size x := x.n * size x.R x.δ
  one x := one_le_mul_of_one_le_of_one_le x.one (size_one x.hr x.hd)

lemma scale_le : size x.R x.δ ≤ weight.size x :=
  le_mul_of_one_le_left (zero_le_one.trans (size_one x.hr x.hd)) x.one

lemma arity : weight.Controls (fun x => (x.n:ℝ)) :=
  weight.size_controls.mono (fun _ => Nat.cast_nonneg _) (fun x =>
    le_mul_of_one_le_right (Nat.cast_nonneg _) (size_one x.hr x.hd))

lemma radius : weight.Controls (fun x => x.R + 4*x.n) := by
  have h : weight.Controls (fun x => x.R) := weight.size_controls.mono hr fun x =>
    le_trans (by unfold size; linarith [inv_pos.mpr x.hd]) x.scale_le
  exact h.add (arity.scale (by norm_num : (0:ℝ) ≤ 4))

lemma width : weight.Controls (fun x => x.δ/8) :=
  weight.size_controls.mono (fun x => div_nonneg x.hd.le (by norm_num))
    (fun x => le_trans (by linarith [x.hu] : x.δ/8 ≤ 1) (weight.one x))

lemma inverse_width : weight.Controls (fun x => (x.δ/8)⁻¹) := by
  have h : weight.Controls (fun x => x.δ⁻¹) := weight.size_controls.mono
    (fun x => (inv_pos.mpr x.hd).le) fun x =>
      le_trans (by unfold size;linarith [x.hr]) x.scale_le
  simp only [inv_div]
  simp only [div_eq_mul_inv]
  exact h.scale (by norm_num)

end Parameters

lemma config_patch (hn : 0 < n) (hd : 0 < δ) (hu : δ ≤ 1) (hr : 0 ≤ R)
    {x : Events n} (hx : ∀ i, ‖x i‖ ≤ R)
    {t : Fin n → ℝ} (ht : Safe δ t) (hb : ∀ i, t i ≤ n*(2*δ+2)) :
    Patch (config x t) (δ/8) (R + 4*n) where
  width := by positivity
  small := by linarith
  large := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
              linarith
  bound i := by
    have he : ‖time (t i)‖ ≤ (4:ℝ)*n := by
      apply (time_norm _).trans
      rw [abs_of_pos (hd.trans_le (ht.1 i))]
      nlinarith [hb i]
    exact (norm_add_le _ _).trans (add_le_add ((spatial_bound _).trans (hx i)) he)
  gaps i j hij := by
    rw [config_time,config_time]
    linarith [ht.2 i j hij]

theorem bound (g : LinearGrowth S (components r T) s α β γ) (unit : Normalized S)
    (et : E1 S) (e : E2 S) (hp : ∀ t ∈ T, r t ≤ p) :
    ∃ (C : ℝ) (b : ℕ), 0 < C ∧
      ∀ {n : ℕ}, 0 < n → ∀ {R δ : ℝ}, 0 ≤ R → 0 < δ → δ ≤ 1 →
        ∀ (a : Fin n → Letter r), (∀ i, a i ∈ allowed (components r T) R) →
        ∀ t : Fin n → ℝ, Safe δ t → (∀ i, t i ≤ n*(2*δ+2)) →
        ‖value (recovered S) a t‖ ≤ (C * (n*size R δ)^b)^n := by
  obtain ⟨C,b,hc,he⟩ := Parameters.arity.coefficient_bound
    Parameters.inverse_width Parameters.width Parameters.radius α β γ s p
  refine ⟨C,b,hc,fun {n} hn {R δ} hr hd hu a ha t ht hb => ?_⟩
  let x : Parameters := ⟨n,R,δ,hn,hr,hd,hu⟩
  apply ((g.window _).point_bound unit et e hp hn (config_patch hn hd hu hr
    (x := Prod.snd ∘ a) (fun i => (ha i).2) ht hb) (i := Prod.fst ∘ a)
    (fun j => (ha j).1)).trans
  exact pow_le_pow_left₀ (he x).1 (he x).2 _

end Sites

end TensorOS

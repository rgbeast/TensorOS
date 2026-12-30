module

public import TensorOS.ReflectedRate
public import TensorOS.ClockVacuum
public import TensorOS.OriginalGrowth

@[expose] public section

/-!
# A quantitative reconstruction criterion involving only real even orders

Reflection positivity controls any positive-time amplitude by the norm of
one state. The squared norm is exactly a single reflected Euclidean value.
This estimate feeds the arity-linear interpolation and boundary arguments.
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
open Gaps Local Sites
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {T : Set Tag} {R δ : ℝ} {S : Distributions r} {A : Schwinger r}

open scoped InnerProductSpace
open ComponentData (Kernels WightmanAxioms)

theorem Sites.dominated (h : OrderedDensity S A) (u : Normalized S) (e : E1a S)
    (p : E2 S) (i : Fin n → Index r) {x : Events n} (hx : x ∈ positiveTimes n) :
    ‖A i x‖^2 ≤ ‖A (joined i i) (glue x x)‖ := by
  let t : Fin n → ℝ := fun j => x j 0
  have ht : StrictMono t := hx.1
  have hw : Newton.asComplex t ∈ PositiveClock.window n := by
    simpa [PositiveClock.window,Chronos.tube,Newton.asComplex,t] using
      (show StrictMono (fun j => x j 0) ∧ ∀ j, 0 < x j 0 from hx)
  have hv := PositiveClock.dominated h e p i x u hw
  rw [(Chronos.qualitative h e p i).trace x t ht,PositiveClock.ket_real i x h e p hw] at hv
  have he : config x t = x := config_original _
  let a : Word r := ⟨n,i,config x t,by rwa [he]⟩
  have hs' := congrArg norm (p.point_inner h a a)
  rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),pointForm,norm_mul,parity_norm,one_mul] at hs'
  have hb : ‖A i (config x t)‖^2 ≤ ‖A (joined i i) (glue (config x t) (config x t))‖ :=
    (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq hs'
  rwa [he] at hb

lemma Sites.radius_cost (hn : 0 < n) (hr : 0 ≤ R) (hd : 0 < δ) {x : Events n}
    (hx : ‖x‖ ≤ R+4*n) : n*size ‖x‖ δ ≤ 5*(n*size R δ)^2 := by
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs := size_one hr hd
  have hu : size ‖x‖ δ ≤ 5*(n*size R δ) := by
    have : size ‖x‖ δ ≤ size R δ + 4*n := by unfold size; linarith
    nlinarith
  calc
    _ ≤ (n*size R δ)*(5*(n*size R δ)) := by
      apply mul_le_mul (le_mul_of_one_le_right (Nat.cast_nonneg _) hs) hu
        (zero_le_one.trans (size_one (norm_nonneg _) hd)) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    _ = _ := by ring

theorem ReflectedGrowth.sites (g : ReflectedGrowth S) (u : Normalized S)
    (e : E1 S) (p : E2 S) : SiteGrowth S := by
  intro T ht
  obtain ⟨C,b,hc,hb⟩ := g T ht
  refine ⟨C*5^b,2*b,by positivity,?_⟩
  intro n hn R δ hr hd hu a ha t hs hq
  let x := config (Prod.snd ∘ a) t
  have hx : ‖x‖ ≤ R+4*n := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    (config_patch hn hd hu hr (x := Prod.snd ∘ a) (fun j => (ha j).2) hs hq).bound
  have hy : Safe δ (fun j => x j 0) := by simpa [x] using hs
  have hh := (Sites.dominated (p.ordered u e) u e.translation p (Prod.fst ∘ a)
    (positive hd (Prod.snd ∘ a) hs)).trans (hb hn hd hu _ (fun j => (ha j).1) x hy)
  have hm : 0 < size R δ := zero_lt_one.trans_le (size_one hr hd)
  rw [pow_add,← sq] at hh
  have hl : 0 < size ‖x‖ δ := zero_lt_one.trans_le (size_one (norm_nonneg _) hd)
  apply (le_of_sq_le_sq hh (by positivity)).trans
  have ht := Sites.radius_cost hn hr hd hx
  rw [pow_mul,mul_assoc C,← mul_pow]
  gcongr

theorem tensor_os_reflected (e : Euclidean S) (g : ReflectedGrowth S) :
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B ∧ OutputGrowth B := by
  obtain ⟨B,⟨hb,hw,hg⟩,_⟩ := tensor_os_sites e (g.sites e.normalized e.invariance e.positive)
  exact ⟨B,⟨hb,hw,hg.original⟩,fun _ k => k.1.unique hb⟩

end TensorOS

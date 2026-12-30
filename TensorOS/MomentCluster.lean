module

public import TensorOS.MomentGrowth
public import TensorOS.TimeCluster

@[expose] public section

/-!
# Clustering of a spacetime-constant hierarchy

The cluster law forces all moments to be powers of the first one.
In particular the example violating the growth condition cannot serve
as a counterexample in the presence of E4.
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

namespace TensorOS.Moment
open MeasureTheory
open Scalar (rank label)
open RealDiagonal
variable {m r : ℕ → ℝ} {n : ℕ}

lemma translated (f : Test n) (s : ℝ) :
    (∫ x, shiftTest (time s) f x) = ∫ x, f x :=
  integral_sub_right_eq_self f (fun _ => time s)

lemma static_pair (a b : Packet rank) {s : ℝ} (hs : 0 ≤ s) :
    connected (hierarchy m) s a b =
      (↑(m (a.size+b.size) - m a.size * m b.size) : ℂ) *
        (conj (∫ x, a.test x) * ∫ y, b.test y) := by
  have hi : (∫ y, (b.later s hs).test y) = ∫ y, b.test y :=
    translated b.test s
  rw [connected, gap_eq _ a b hs, matrix_entry, hi, mean, mean, value, value,
    Complex.ofReal_sub, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
  change (m (a.size + b.size) : ℂ) * (conj (∫ x, a.test x) * ∫ y, b.test y) -
    ((m a.size : ℂ) * conj (∫ x, a.test x)) * ((m b.size : ℂ) * ∫ y, b.test y) = _
  ring

def packet (n : ℕ) : Packet rank :=
  let a := ProbeFamily.standard.localTest (columns n) 0
  ⟨n,fun _ => label,a.f,a.inside⟩

lemma total (n : ℕ) : (∫ x, (packet n).test x) = 1 :=
  (ProbeFamily.standard.normalized (columns n) 0).total

theorem factor (h : Basic (hierarchy m)) (e : E4 (hierarchy m)) (a b : ℕ) :
    m (a+b) = m a * m b := by
  have hl := e.time_decay h.normalized h.invariance h.positive h.symmetry
    (packet a) (packet b) (fun k => Nat.cast_nonneg k) tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun _ : ℕ => (↑(m (a+b) - m a * m b) : ℂ)) atTop (𝓝 0) := by
    apply hl.congr'
    filter_upwards with k
    rw [static_pair _ _ (Nat.cast_nonneg k), total, total, map_one, one_mul, mul_one]
    rfl
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hu))

theorem cluster_iff (h : Basic (hierarchy m)) (h₀ : m 0 = 1) :
    E4 (hierarchy m) ↔ ∀ n : ℕ, m n = m 1 ^ n := by
  constructor
  · intro e n
    induction n with
    | zero => rw [pow_zero,h₀]
    | succ n ih => rw [factor h e,ih,pow_succ]
  · intro g
    apply (h.cluster_iff one_pos).mp
    intro a _ j
    refine ⟨0,?_⟩
    have ht : m (a.size+a.size) = m a.size * m a.size := by
      rw [g (a.size+a.size),g a.size,pow_add]
    rw [static_pair _ _ (by positivity), ht, sub_self, Complex.ofReal_zero, zero_mul,
      Complex.zero_re]
    positivity

theorem cluster_growth (h : Basic (hierarchy m)) (h₀ : m 0 = 1) (e : E4 (hierarchy m)) :
    OriginalGrowth (hierarchy m) := by
  apply (power_iff h).mpr
  refine ⟨|m 1|+1,0,by positivity,?_⟩
  intro n _
  rw [(cluster_iff h h₀).mp e (n+n),abs_pow,pow_zero,mul_one]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right zero_le_one) _

end TensorOS.Moment

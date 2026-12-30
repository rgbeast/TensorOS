module

public import TensorOS.CoreDomain

@[expose] public section

/-!
# The compact shell estimate as a local domination

A test localized to one small ball is controlled by its absolute
integral. The coefficient on that ball has a common pointwise envelope
after multiplication by any flat test.
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace TensorOS.CompactOS
open MeasureTheory Separated Metric
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

variable {L : CoreForm n} {C : ℝ} {N : ℕ} {x y z : Events n} {d δ : ℝ}

lemma spacing_upper (h : Spacing y δ) (hz : z ∈ diagonals n) :
    δ ≤ 2 * dist y z := by
  obtain ⟨i,j,hij,he⟩ := hz
  have hu (q : Fin n) : dist (y q) (z q) ≤ dist y z := by
    rw [dist_eq_norm,dist_eq_norm]
    exact norm_le_pi_norm (y-z) q
  calc
    δ ≤ dist (y i) (y j) := by rw [dist_eq_norm]; exact h.pair _ _ hij
    _ ≤ dist (y i) (z i) + dist (y j) (z i) := dist_triangle_right _ _ _
    _ ≤ 2 * dist y z := by rw [two_mul]; exact add_le_add (hu _) (he.symm ▸ hu j)

lemma local_ratio (h : Spacing x d)
    (u : d = 1 ∨ ∃ z ∈ diagonals n, dist x z ≤ d)
    (hy : dist y x ≤ d) (p : Spacing y δ) :
    (1+(1+‖x‖))/(d/2) ≤ 24*((1+‖y‖)/δ) := by
  have hp : δ ≤ 4*d := by
    rcases u with rfl|⟨z,hz,hz'⟩
    · linarith [p.le_one]
    linarith [spacing_upper p hz,dist_triangle y x z]
  have hx : 1+(1+‖x‖) ≤ 3*(1+‖y‖) := by
    linarith [norm_sub_norm_le x y,dist_eq_norm x y,dist_comm x y,norm_nonneg y,h.le_one]
  have he := mul_le_mul hx hp p.pos.le (show 0 ≤ 3*(1+‖y‖) by positivity)
  have hd := h.pos
  have hδ := p.pos
  field_simp
  linarith

/-- A neighborhood with a single coefficient for every compact test
on it, and an envelope for that coefficient valid at every point. -/
def LocalBound (L : CoreForm n) (C : ℝ) (N : ℕ) (x : Events n) :=
  ∃ V ∈ 𝓝 x, ∃ b : ℝ, 0 ≤ b ∧
    (∀ g : CoreTest n, tsupport ⇑g.val ⊆ V →
      ‖L g‖ ≤ b * ∫ y, ‖g.val y‖) ∧
    ∀ y ∈ V, ∀ δ, Spacing y δ → b ≤ C * ((1+‖y‖)/δ)^N

lemma Bound.localize (h : Bound L C N) (hp : 0 ≤ C) (hx : Injective x) :
    LocalBound L (C * 24^N) N x := by
  obtain ⟨d,hd,hu⟩ := pick hx
  let V := {y : Events n | Spacing y (d/2) ∧ ‖y‖ ≤ 1+‖x‖} ∩ closedBall x d
  have hv : V ∈ 𝓝 x := inter_mem (Shell.neighborhood hd) (closedBall_mem_nhds _ hd.pos)
  have h₀ := hd.pos
  refine ⟨V,hv,C * ((1+(1+‖x‖))/(d/2))^N,by positivity,?_,?_⟩
  · intro g hg
    apply h (half_pos hd.pos) ((half_lt_self hd.pos).le.trans hd.le_one) (by positivity)
    intro y hy
    exact (hg (subset_tsupport ⇑g.val hy)).1
  intro y hy δ p
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (local_ratio hd hu hy.2 p) N) hp

def envelope (C : ℝ) (N k : ℕ) (f : CoreTest n) (y : Events n) :=
  (1+‖y‖)^(-(k:ℝ)) * (C * cost N k f.val)

lemma envelope_bound (f : CoreTest n) (k : ℕ) (hp : 0 ≤ C) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ δ, Spacing y δ → b ≤ C * ((1+‖y‖)/δ)^N) :
    b * ‖f.val y‖ ≤ envelope C N k f y := by
  have he := translated_majorant (x := y) (u := 0) (z := (b:ℂ)) (N := N)
    hp k f.val (includeTest n f) (by simp) (by simpa [Real.norm_of_nonneg hb] using h)
  simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb] using! he

end TensorOS.CompactOS

module

public import TensorOS.DecayRates

@[expose] public section

/-!
# The closed linear subspace selected by the rate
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


namespace TensorOS.Decay

open scoped InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R : ℕ → H →L[ℂ] H} {d b c : ℝ} {v w : H} {a : ℕ → H}

theorem Rate.scale (h : Rate R d a) (hd : 0 < d) (m : ℕ) :
    Rate R d (fun k => (k:ℝ)^m • a k) := by
  intro b hb
  obtain ⟨t,ht,htb⟩ := exists_between hb
  refine ((h t ht).and_eventually (geometric (hd.trans ht) htb 1 (m*2))).mono ?_
  rintro k ⟨hk,hh⟩
  rw [one_mul,pow_mul] at hh
  change ‖(R k).restrictScalars ℝ ((k:ℝ)^m • a k)‖^2 ≤ _
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow]
  exact (mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans hh

theorem Rate.sub (h : Rate R d a) (hd : 0 < d) {x : ℕ → H}
    (hx : ∀ k, Steps R d (x k)) (ht : Tendsto x atTop (𝓝 v)) :
    Rate R d (fun k => a k - x k) := by
  intro b hb
  obtain ⟨r,hr,hb'⟩ := exists_between hb
  have ht' : ∀ᶠ k in atTop, ‖R 0 (x k)‖^2 ≤ ‖R 0 v‖^2+1 :=
    ((((R 0).continuous.tendsto v).comp ht).norm.pow 2).eventually
      (ge_mem_nhds (lt_add_one _))
  refine ((h r hr).and_eventually (ht'.and
    (geometric (hd.trans hr) hb' (2*(1+(‖R 0 v‖^2+1))) 0))).mono ?_
  rintro k ⟨hk,hk',htk⟩
  rw [pow_zero,mul_one] at htk
  have hv := ((hx k).bound hd k).trans
    (mul_le_mul (pow_le_pow_left₀ hd.le hr.le k) hk' (sq_nonneg _) (pow_nonneg (hd.trans hr).le _))
  rw [map_sub]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖R k (a k)‖ - ‖R k (x k)‖)]

theorem Steps.rate (h : Steps R d v) (hd : 0 < d) : Rate R d (fun _ => v) :=
  fun _ hb => (h.eventually_le hd hb).frequently

theorem Steps.smul (h : Steps R d v) (c : ℂ) : Steps R d (c • v) := by
  intro k
  rw [map_smul,map_smul,norm_smul,norm_smul,mul_pow,mul_pow,mul_left_comm d]
  exact mul_le_mul_of_nonneg_left (h k) (sq_nonneg _)

theorem Steps.add (h : Steps R d v) (g : Steps R d w) (L : Laws R) (hd : 0 < d) :
    Steps R d (v+w) := by
  have hn : Steps R d (-w) := by simpa using g.smul (-1)
  have ht := (h.rate hd).sub hd (fun _ => hn) tendsto_const_nhds
  simpa only [sub_neg_eq_add] using L.of_rate hd tendsto_const_nhds ht

def space (L : Laws R) (hd : 0 < d) : Submodule ℂ H where
  carrier := {v | Steps R d v}
  zero_mem' := by intro k; simp
  add_mem' := fun hx hy => Steps.add hx hy L hd
  smul_mem' := fun c _ hx => Steps.smul hx c

theorem closed (L : Laws R) (hd : 0 < d) : IsClosed (space L hd : Set H) := by
  change IsClosed {x | ∀ k, ‖R (k+1) x‖^2 ≤ d * ‖R k x‖^2}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

variable [CompleteSpace H]

instance (L : Laws R) (hd : 0 < d) : CompleteSpace (space L hd) :=
  (closed L hd).completeSpace_coe

end TensorOS.Decay

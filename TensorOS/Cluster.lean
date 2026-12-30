module

public import TensorOS.Vacuum

@[expose] public section

/-!
# Spatial factorization for reflected packets

We state E4 with separate witnesses for the translated test and its
tensor product. All evaluations are on the zero-diagonal subspace.
Only a ray of spatial translations is needed in the application.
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
open scoped InnerProductSpace
open JointVacuum (lattice join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}

def E4 (S : Distributions r) : Prop :=
  ∀ {n m : ℕ} (i : Fin n → Index r) (j : Fin m → Index r)
    (f : ZeroTest n) (g : ZeroTest m) (ε : ℝ), 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ x : Point, x 0 = 0 → R^2 < spaceSq x →
    ∀ g' : ZeroTest m, (∀ y, g'.val y = g.val (fun k => y k - x)) →
    ∀ h : ZeroTest (n+m), (∀ y, h.val y =
      f.val (y ∘ Fin.castAdd m) * g'.val (y ∘ Fin.natAdd n)) →
    ‖S (Fin.append i j) h - S i f * S j g‖ < ε

lemma spaceSq_step_lattice (k : ℕ) : spaceSq (step (lattice k)) = (k : ℝ)^2 := by
  simp [spaceSq,Fin.sum_univ_three,step,lattice]

theorem E4.packets (h : E4 S) (e : E2 S) {d : ℕ → Space3}
    (hd : ∀ R : ℝ, 0 < R → ∀ᶠ k in atTop, R^2 < spaceSq (step (d k)))
    (a b : Packet r) :
    Tendsto (fun k => reflectedForm S a (b.across (d k))) atTop
      (𝓝 (conj (mean S a) * mean S b)) := by
  let i := a.labels ∘ Fin.rev
  have ht : Tendsto (fun k => S (Fin.append i b.labels) (a.pair (b.across (d k))))
      atTop (𝓝 (S i (leftTest a) * mean S b)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨R,hR,h⟩ := h i b.labels (leftTest a) b.zeroTest ε hε
    filter_upwards [hd R hR] with k hk
    rw [dist_eq_norm]
    refine h _ (step_time _) hk (b.across (d k)).zeroTest (fun _ => rfl)
      (a.pair (b.across (d k))) (fun x => ?_)
    change reflectedProduct a.test (shiftTest (step (d k)) b.test) x = _
    rw [reflected_apply,leftTest_apply]
    rfl
  have hv := ht.const_mul (parity a.labels)
  dsimp only [i] at hv
  rw [← mul_assoc,e.left_mean] at hv
  apply hv.congr'
  filter_upwards with k
  have hw : a.word (b.across (d k)) = Fin.append (a.labels ∘ Fin.rev) b.labels :=
    join_order _ _ _
  exact congrArg (parity a.labels * ·) (congrArg
    (fun t => S t (a.pair (b.across (d k)))) hw.symm)

section Unitary
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma unitary_error (T : H ≃ₗᵢ[ℂ] H) (u v x y : H) :
    dist ⟪u,T v⟫_ℂ ⟪x,T y⟫_ℂ ≤ ‖u-x‖ * ‖v‖ + ‖x‖ * ‖v-y‖ := by
  rw [dist_eq_norm, show ⟪u,T v⟫_ℂ - ⟪x,T y⟫_ℂ =
      ⟪u-x,T v⟫_ℂ + ⟪x,T (v-y)⟫_ℂ by rw [map_sub,inner_sub_left,inner_sub_right]; ring]
  exact (norm_add_le _ _).trans (add_le_add
    (by simpa only [T.norm_map] using norm_inner_le_norm (𝕜 := ℂ) (u-x) (T v))
    (by simpa only [T.norm_map] using norm_inner_le_norm (𝕜 := ℂ) x (T (v-y))))

lemma unitary_limit {T : ℕ → H ≃ₗᵢ[ℂ] H} {u v : H} {x y : ℕ → H} {a : ℕ → ℂ} {b : ℂ}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v)) (ha : Tendsto a atTop (𝓝 b))
    (h : ∀ l, Tendsto (fun k => ⟪x l,T k (y l)⟫_ℂ) atTop (𝓝 (a l))) :
    Tendsto (fun k => ⟪u,T k v⟫_ℂ) atTop (𝓝 b) := by
  have ht : Tendsto (fun l => ‖u-x l‖ * ‖v‖ + ‖x l‖ * ‖v-y l‖ + dist (a l) b) atTop (𝓝 0) := by
    simpa using! ((((tendsto_const_nhds (x := u)).sub hx).norm.mul_const ‖v‖).add
      (hx.norm.mul ((tendsto_const_nhds (x := v)).sub hy).norm)).add
      (ha.dist (tendsto_const_nhds (x := b)))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨l,hl⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [Metric.tendsto_nhds.mp (h l) _ (half_pos hε)] with k hk
  have he := unitary_error (T k) u v (x l) (y l)
  refine (dist_triangle _ ⟪x l,T k (y l)⟫_ℂ _).trans_lt ?_
  exact (add_le_add he (dist_triangle _ (a l) b)).trans_lt (by linarith)

end Unitary

theorem E4.points_along (h : E4 S) (e : E2 S) (et : E1a S) (ha : OrderedDensity S A)
    {d : ℕ → Space3}
    (hd : ∀ R : ℝ, 0 < R → ∀ᶠ k in atTop, R^2 < spaceSq (step (d k))) (a b : Word r) :
    Tendsto (fun k => pointForm A a (b.across (d k))) atTop
      (𝓝 (conj (A a.labels a.config) * A b.labels b.config)) := by
  let p := a.approximation
  let q := b.approximation
  let T := fun k => e.spatial et (d k)
  have ht := ((Complex.continuous_conj.tendsto _).comp (ha.mean_limit p)).mul (ha.mean_limit q)
  have hv := unitary_limit (T := T) (e.state_limit ha p) (e.state_limit ha q) ht
  have he (l : ℕ) : Tendsto
      (fun k => ⟪e.vector (p.packet l),T k (e.vector (q.packet l))⟫_ℂ) atTop
      (𝓝 (conj (mean S (p.packet l)) * mean S (q.packet l))) := by
    apply (h.packets e hd _ _).congr'
    filter_upwards with k
    simp only [T,e.spatial_vector,e.gram]
  apply (hv he).congr'
  filter_upwards with k
  simp only [T,e.spatial_state et ha,e.point_inner ha]

theorem E4.points (h : E4 S) (e : E2 S) (et : E1a S) (ha : OrderedDensity S A) (a b : Word r) :
    Tendsto (fun k => pointForm A a (b.across (lattice k))) atTop
      (𝓝 (conj (A a.labels a.config) * A b.labels b.config)) := by
  apply h.points_along e et ha (d := lattice) _ a b
  intro R hR
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R)] with k hk
  rw [spaceSq_step_lattice]
  exact pow_lt_pow_left₀ hk hR.le (by decide)

end TensorOS

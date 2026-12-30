module

public import TensorOS.ScanTotal
public import TensorOS.GermCode

@[expose] public section

/-!
# Determination by increasingly accurate means of the same slab chains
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


namespace TensorOS.Scan

open TopologicalSpace Metric
open scoped InnerProductSpace
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Tag : Type} {r : Tag → ℕ} {A : Schwinger r} {S : Distributions r}

open CompactOS
open Laplace.Germ (cell close_cell)
variable {T : Distributions r} (x : Pos n) (i : Fin n → Index r)

def value (x : Pos n) (i : Fin n → Index r) (S : Distributions r) (j k : ℕ) :=
  mean S (chain x i j k).packet

def code (x : Pos n) (i : Fin n → Index r) (S : Distributions r) (k : ℕ) :=
  cell (width k / 2) (value x i S (direction k) k)

lemma traces (h : Basic S) : Tracks x (densityOf S i) (value x i S) := by
  let e : E2 S := h.positive
  have d := (e.full_density h.normalized h.invariance h.symmetry).ordered
  let L := (innerSL ℂ e.omega).restrictScalars ℝ
  intro j m
  have hh := (L.continuous.tendsto _).comp (product_tracks e d h.invariance i x j m)
  rw [map_zero] at hh
  refine hh.congr fun k => ?_
  change L ((k:ℝ)^m • (samples e x i j k - e.point i (center x j k))) =
    (k:ℝ)^m • (value x i S j k - densityOf S i (center x j k))
  rw [map_smul,map_sub,e.point_eq _ (positive _ _ _)]
  change _ • (⟪e.omega,e.vector _⟫_ℂ - ⟪e.omega,e.state _⟫_ℂ) = _
  rw [e.packet_mean,e.state_mean d]
  rfl

def Close (x : Pos n) (i : Fin n → Index r) (S T : Distributions r) :=
  ∃ C : ℝ, ∀ j : ℕ, ∃ᶠ k in atTop, direction k = j ∧
    ‖value x i S j k - value x i T j k‖ ≤ C * width k

theorem agree_tracked {v w : Events n → ℂ} {p q : ℕ → ℕ → ℂ} {C : ℝ}
    (hv : AnalyticOnNhd ℝ v (Separated.clear n)) (hw : AnalyticOnNhd ℝ w (Separated.clear n))
    (t : Tracks x v p) (l : Tracks x w q)
    (h : ∀ j, ∃ᶠ k in atTop, direction k = j ∧ ‖p j k - q j k‖ ≤ C * width k) :
    EqOn v w (Separated.clear n) := by
  let f := v - w
  let a := fun j k => p j k - q j k
  have ha : Tracks x f a := by
    intro j m
    have he := (t j m).sub (l j m)
    rw [sub_zero] at he
    refine he.congr fun k => ?_
    simp only [Function.comp_apply,f,a,Pi.sub_apply,smul_sub]
    abel
  have ho : chronological n ⊆ Separated.clear n := fun _ hy => chronological_injective hy
  have hf : AnalyticOnNhd ℝ f (chronological n) :=
    (hv.sub hw).mono ho
  have hp : AnalyticOnNhd ℝ f (positiveTimes n) := hf.mono (fun _ hy => hy.1)
  have hh (j : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ), ContinuousLinearMap.id ℂ ℂ (f (line x j t)) = 0 := by
    refine (ha j).detect (length_pos x j) (on_lines hp x j _ (left_mem_Icc.mpr zero_le_one))
      (ContinuousLinearMap.id ℂ ℂ) ?_
    intro m z hz
    by_contra hn
    have hm := (width_limit m).const_mul C
    rw [mul_zero] at hm
    obtain ⟨k,⟨_,hk⟩,hk'⟩ :=
      ((h j).and_eventually (hm.eventually_lt hz.norm (norm_pos_iff.mpr hn))).exists
    apply hk'.not_ge
    change ‖(k:ℝ)^m • a j k‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hk (by positivity)
  have he : EqOn v w (positiveTimes n) :=
    fun y hy => sub_eq_zero.mp (propagate hp _ hh y hy)
  have hc := (hv.mono ho).eqOn_of_preconnected_of_eventuallyEq
    (hw.mono ho) (Laplace.Window.convex n).isPreconnected x.property.1
    (he.eventuallyEq_of_mem ((positiveTimes_open n).mem_nhds x.property))
  exact Separated.analytic_ordered hv hw hc

theorem close_iff (u : Basic S) (v : Basic T) : Close x i S T ↔ S i = T i := by
  constructor
  · rintro ⟨C,h⟩
    have hs := E2.full_density u.positive u.normalized u.invariance u.symmetry
    have ht := E2.full_density v.positive v.normalized v.invariance v.symmetry
    have hall := agree_tracked x (hs.analytic i) (ht.analytic i) (traces x i u) (traces x i v) h
    apply ContinuousLinearMap.ext
    intro f
    rw [hs.pair,ht.pair,Reverse.flat_congr hall f]
  intro h
  refine ⟨1,fun j => (returns j).mono fun k hk => ⟨hk,?_⟩⟩
  change ‖S i _ - T i _‖ ≤ _
  rw [h,sub_self,norm_zero,one_mul]
  exact (width_pos k).le

theorem code_iff (u : Basic S) (v : Basic T) :
    (∀ j, ∃ᶠ k in atTop, direction k = j ∧ code x i S k = code x i T k) ↔ S i = T i := by
  constructor
  · intro h
    apply (close_iff x i u v).mp
    refine ⟨1,fun j => (h j).mono ?_⟩
    rintro k ⟨hk,he⟩
    rw [code,code,hk] at he
    refine ⟨hk,?_⟩
    rw [one_mul]
    exact (close_cell (half_pos (width_pos k)) he).trans_eq (add_halves _)
  intro h j
  refine (returns j).mono fun k hk => ⟨hk,?_⟩
  change cell _ (S i _) = cell _ (T i _)
  rw [h]

end TensorOS.Scan

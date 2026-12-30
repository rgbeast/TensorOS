module

public import TensorOS.MasslessWords
public import TensorOS.GappedReconstruction

@[expose] public section

/-!
# Clustering with arbitrary simultaneous spatial translations

The time separation alone controls every cross entry. We use this
in the mixed point criterion for the full flat-test cluster property.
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


namespace TensorOS.Gaussian

open scoped InnerProductSpace
open MeasureTheory
open Scalar (rank label)
open Separated
variable {n m : ℕ}

theorem array_shift (x : Events n) (v : Point) :
    array (x + fun _ => v) = array x := by
  funext i j
  exact covariance_shift _ _ _

lemma covariance_decay (x y : Point) (v : ℕ → Point)
    (h : Tendsto (fun k => v k 0) atTop atTop) :
    Tendsto (fun k => covariance x (y + v k)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => (y + v k - x) 0) atTop atTop := by
    apply tendsto_atTop.mpr
    intro r
    filter_upwards [h.eventually (eventually_ge_atTop (r + x 0 - y 0))] with k hk
    simp only [Pi.sub_apply,Pi.add_apply]
    linarith
  have hd : Tendsto (fun k => radiusSq (y+v k-x)) atTop atTop :=
    tendsto_atTop_mono (fun k => radius_coord _ 0)
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht)
  exact tendsto_inv_atTop_zero.comp hd

lemma block_decay (x : Events n) (y : Events m) (v : ℕ → Point)
    (h : Tendsto (fun k => v k 0) atTop atTop) :
    Tendsto (fun k => moment (array (glue x (y+fun _ => v k)))) atTop
      (𝓝 (moment (array x) * moment (array y))) := by
  let F (k : ℕ) := block (array x) (array y)
    (fun i j => covariance (reflect (x i)) (y j + v k))
  have he : Tendsto F atTop (𝓝 (block (array x) (array y) 0)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    cases i <;> cases j
    · exact tendsto_const_nhds
    · exact covariance_decay _ _ v h
    · exact covariance_decay _ _ v h
    exact tendsto_const_nhds
  rw [← independent]
  apply (moment_cont.continuousAt.tendsto.comp he).congr
  intro k
  rw [insert,array_shift]
  rfl

theorem mixed_decay (p : ℕ) : Reverse.MixedDecay (density p) := by
  intro a b d _ s hs ht
  let v k := time (s k) + step (d k)
  have hv : Tendsto (fun k => v k 0) atTop atTop := by
    simpa only [v,Pi.add_apply,time_time,step_time,add_zero] using ht
  have ht' := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((block_decay a.config b.config v hv).pow p)
  have hp : parity a.labels = 1 := by simp [parity,rank]
  simp only [pointForm,hp,one_mul,density,Complex.conj_ofReal,← Complex.ofReal_mul]
  unfold value
  rw [← mul_pow]
  apply ht'.congr
  intro k
  change (↑(moment (array (glue a.config (b.config+fun _ => v k)))^p) : ℂ) = _
  simp only [Word.later,Word.across,Word.shift,add_assoc,v]
  rfl

theorem cluster (p : ℕ) {S : Distributions rank} (h : Basic S)
    (e : OrderedDensity S (density p)) : E4 S :=
  (mixed_iff h.normalized h.invariance h.positive h.symmetry e).mp (mixed_decay p)

end TensorOS.Gaussian

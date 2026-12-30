module

public import TensorOS.Mollifiers
public import TensorOS.OneGap

@[expose] public section

/-!
# Ordered point values as limits of smeared reflection forms

A continuous density on ordered configurations suffices at this stage.
An analytic continuation is one possible source of such a density.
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
open MeasureTheory
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {m : ℕ} {S : Distributions r} {A : Schwinger r} {F : AnalyticData.Family r}

theorem OrderedDensity.unique {B : Schwinger r} (h : OrderedDensity S A)
    (k : OrderedDensity S B) (i : Fin n → Index r) : EqOn (A i) (B i) (chronological n) :=
  recover (chronological_open n) (fun _ => chronological_injective)
    (h.continuous i) (k.continuous i)
    fun f hc hs => (h.pairing i f hc hs).symm.trans (k.pairing i f hc hs)

structure Word (r : Tag → ℕ) where
  size : ℕ
  labels : Fin size → Index r
  config : Events size
  positive : config ∈ positiveTimes size

namespace Word
variable (a b : Word r)

structure Approximation (a : Word r) where
  tests : ℕ → Test a.size
  support : ∀ k, tsupport ⇑(tests k) ⊆ positiveTimes a.size
  tends : Concentrates atTop tests a.config

def approximation : a.Approximation :=
  let h := probes ((positiveTimes_open a.size).mem_nhds a.positive)
  ⟨h.choose,h.choose_spec.2,h.choose_spec.1⟩

def Approximation.packet {a : Word r} (p : a.Approximation) (k : ℕ) : Packet r :=
  ⟨a.size,a.labels,p.tests k,p.support k⟩

def shift (x : Point) (hx : 0 ≤ x 0) : Word r where
  size := a.size
  labels := a.labels
  config := a.config + fun _ => x
  positive := positive_shift hx (by rw [add_sub_cancel_right]; exact a.positive)

def Approximation.shift {a : Word r} (p : a.Approximation) (x : Point) (hx : 0 ≤ x 0) :
    (a.shift x hx).Approximation where
  tests k := shiftTest x (p.tests k)
  support k := shift_support hx (p.support k)
  tends := p.tends.shift x

lemma Approximation.packet_shift {a : Word r} (p : a.Approximation) (x : Point)
    (hx : 0 ≤ x 0) (k : ℕ) : (p.shift x hx).packet k = (p.packet k).shift x hx := rfl

end Word

def pointForm (A : Schwinger r) (a b : Word r) : ℂ :=
  parity a.labels * A (joined a.labels b.labels) (glue a.config b.config)

abbrev Packet.zeroTest (a : Packet r) : ZeroTest a.size :=
  ⟨a.test,flat_off fun _ hx => chronological_injective (a.support hx).1⟩

def mean (S : Distributions r) (a : Packet r) := S a.labels a.zeroTest

variable {a b : Word r}

theorem OrderedDensity.mean_limit (h : OrderedDensity S A) (p : a.Approximation) :
    Tendsto (fun k => mean S (p.packet k)) atTop (𝓝 (A a.labels a.config)) := by
  refine (p.tends.integral (chronological_open _) a.positive.1 (h.continuous a.labels)).congr' ?_
  filter_upwards with k
  exact (h.pairing a.labels (p.packet k).zeroTest (p.tends.probe k).compact
    (fun _ hx => (p.support k hx).1)).symm

theorem OrderedDensity.form_limit (h : OrderedDensity S A) (p : a.Approximation)
    (q : b.Approximation) :
    Tendsto (fun ij : ℕ × ℕ => reflectedForm S (p.packet ij.1) (q.packet ij.2))
      atTop (𝓝 (pointForm A a b)) := by
  rw [← prod_atTop_atTop_eq]
  have h₁ := p.tends.comp (tendsto_fst (g := atTop (α := ℕ)))
  have h₂ := q.tends.comp (tendsto_snd (f := atTop (α := ℕ)))
  have hp := h₁.pair h₂
  have hl := hp.integral (chronological_open _) (glue_ordered a.positive b.positive)
    (h.continuous (joined a.labels b.labels))
  refine (hl.const_mul (parity a.labels)).congr' ?_
  filter_upwards with ij
  exact congrArg (parity a.labels * ·)
    (h.pairing ((p.packet ij.1).word (q.packet ij.2))
      ((p.packet ij.1).pair (q.packet ij.2)) (hp.probe ij).compact
      ((p.packet ij.1).ordered (q.packet ij.2))).symm

end TensorOS

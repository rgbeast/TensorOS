module

public import TensorOS.SparseCriterion

@[expose] public section

/-!
# Integer observations suffice for uniqueness of the Euclidean distributions

These readings require progressively finer precision. This is an injectivity
theorem, with no fixed-precision stability or finite stopping rule.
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
open ComponentData (SameThrough)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S R : Distributions r}

namespace Laplace.Germ
variable (a : Chamber n)

def cell (w : ℝ) (z : ℂ) : ℤ × ℤ := (⌊z.re / w⌋,⌊z.im / w⌋)

lemma close_real {w : ℝ} (hw : 0 < w) {u v : ℝ} (h : ⌊u / w⌋ = ⌊v / w⌋) :
    |u-v| ≤ w := by
  have ht : |u / w - v / w| ≤ 1 := by
    have ha := Int.floor_le (u / w)
    have hb := Int.lt_floor_add_one (u / w)
    rw [h] at ha hb
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (v / w),Int.lt_floor_add_one (v / w)]
  rwa [← sub_div,abs_div,abs_of_pos hw,div_le_iff₀ hw,one_mul] at ht

lemma close_cell {w : ℝ} (hw : 0 < w) {u v : ℂ} (h : cell w u = cell w v) :
    ‖u-v‖ ≤ w+w :=
  (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (close_real hw (congrArg Prod.fst h)) (close_real hw (congrArg Prod.snd h)))

def code (L : ZeroTest n →L[ℂ] ℂ) (j k : ℕ) :=
  cell (step a j k ^ (k+1)/2) (L (test a j k))

theorem code_iff (u : Basic S) (v : Basic R) (i : Fin n → Index r) :
    (∀ j, ∃ᶠ k in atTop, code a (S i) j k = code a (R i) j k) ↔ S i = R i := by
  constructor
  · intro h
    apply (readings_iff a u v i).mp
    intro j
    refine (h j).mono fun k hk => ?_
    exact (close_cell (half_pos (pow_pos (pos a j k) (k+1))) hk).trans_eq (add_halves _)
  · intro h j
    rw [h]
    exact Eventually.frequently (Eventually.of_forall fun _ => rfl)

theorem separates (u : Basic S) (v : Basic R) (i : Fin n → Index r) (hne : S i ≠ R i) :
    ∃ j, ∀ᶠ k in atTop, code a (S i) j k ≠ code a (R i) j k := by
  have hh := mt (code_iff a u v i).mp hne
  obtain ⟨j,hj⟩ := not_forall.mp hh
  exact ⟨j,Classical.byContradiction hj⟩

end Laplace.Germ

namespace SchwingerRange
open Laplace.Germ
variable (a : ∀ n, Chamber n) (x y : SchwingerRange r) {d : ℕ}

def SameCode (d : ℕ) :=
  ∀ {n : ℕ}, n ≤ d → ∀ (i : Fin n → Index r) (j : ℕ),
    ∃ᶠ k in atTop, code (a n) (x.val i) j k = code (a n) (y.val i) j k

theorem code_through : SameCode a x y d ↔ SameThrough x.kernels y.kernels d := by
  rw [← orders_iff]
  exact ⟨fun h _ hn i => (code_iff _ x.property.1.basic y.property.1.basic i).mp (h hn i),
    fun h _ hn i => (code_iff _ x.property.1.basic y.property.1.basic i).mpr (h hn i)⟩

theorem SameCode.probes {a : ∀ n, Chamber n} {x y : SchwingerRange r}
    (h : SameCode a x y d) : SameProbes x y d :=
  probes_iff.mpr ((code_through a x y).mp h)

end SchwingerRange

end TensorOS

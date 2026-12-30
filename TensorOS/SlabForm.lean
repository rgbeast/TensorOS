module

public import TensorOS.SlabTest

@[expose] public section

/-!
# A continuous ambient form to compare slab approximants

The chosen Hahn–Banach extensions play no role on supported inputs.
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

variable (X : Distributions r) (i : Fin n → Index r) (j : Fin m → Index r)

def ambient (f : Test n) (g : Test m) :=
  parity i * Local.extension (X (joined i j)) (reflectedProduct f g)

theorem ambient_continuous : Continuous (Function.uncurry (ambient X i j)) :=
  continuous_const.mul ((Local.extension _).continuous.comp (reflected_cont _ _))

theorem ambient_packet (a b : Packet r) :
    ambient X a.labels b.labels a.test b.test = reflectedForm X a b :=
  congrArg (parity a.labels * ·) (Local.extension_apply _ (a.pair b))

lemma ambient_zero_left (g : Test m) : ambient X i j 0 g = 0 := by
  have he : reflectedProduct (0 : Test n) g = 0 := by
    apply SchwartzMap.ext
    simp [reflected_apply]
  rw [ambient,he,map_zero,mul_zero]

lemma ambient_zero_right (f : Test n) : ambient X i j f 0 = 0 := by
  have he : reflectedProduct f (0 : Test m) = 0 := by
    apply SchwartzMap.ext
    simp [reflected_apply]
  rw [ambient,he,map_zero,mul_zero]

lemma ambient_add_left (f u : Test n) (g : Test m) :
    ambient X i j (f+u) g = ambient X i j f g + ambient X i j u g := by
  have he : reflectedProduct (f+u) g = reflectedProduct f g + reflectedProduct u g := by
    apply SchwartzMap.ext
    intro x
    simp [reflected_apply,add_mul]
  simp only [ambient,he,map_add,mul_add]

lemma ambient_add_right (f : Test n) (g v : Test m) :
    ambient X i j f (g+v) = ambient X i j f g + ambient X i j f v := by
  have he : reflectedProduct f (g+v) = reflectedProduct f g + reflectedProduct f v := by
    apply SchwartzMap.ext
    intro x
    simp [reflected_apply,mul_add]
  simp only [ambient,he,map_add,mul_add]

lemma ambient_smul_left (c : ℂ) (f : Test n) (g : Test m) :
    ambient X i j (c • f) g = conj c * ambient X i j f g := by
  have he : reflectedProduct (c • f) g = conj c • reflectedProduct f g := by
    apply SchwartzMap.ext
    intro x
    simp [reflected_apply,mul_assoc]
  simp only [ambient,he,map_smul,smul_eq_mul]
  ring

lemma ambient_smul_right (c : ℂ) (f : Test n) (g : Test m) :
    ambient X i j f (c • g) = c * ambient X i j f g := by
  have he : reflectedProduct f (c • g) = c • reflectedProduct f g := by
    apply SchwartzMap.ext
    intro x
    simp [reflected_apply,mul_left_comm]
  simp only [ambient,he,map_smul,smul_eq_mul]
  ring

end TensorOS.CompactOS

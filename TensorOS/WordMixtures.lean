module

public import TensorOS.ChannelMixing

@[expose] public section

/-!
# Finite substitutions and the reversed first word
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


namespace TensorOS.Cartesian

open MeasureTheory
variable {n m : ℕ}

variable {I E H : Type} (B : I → Type) [∀ i, Fintype (B i)]
variable (i : Fin n → I) (j : Fin m → I)

abbrev Choices (i : Fin n → I) := (k : Fin n) → B (i k)

def pack (u : Choices B i) : Fin n → Σ s, B s := fun k => ⟨i k,u k⟩

omit [∀ i, Fintype (B i)] in
lemma pack_inj : Injective (pack B i) := by
  intro u v h
  funext k
  exact eq_of_heq (Sigma.mk.inj (congrFun h k)).2

omit [∀ i, Fintype (B i)] in
lemma pack_intro (y : Fin n → Σ s, B s) (h : Sigma.fst ∘ y = i) :
    ∃ u : Choices B i, pack B i u = y := by
  subst i
  exact ⟨fun k => (y k).2,rfl⟩

lemma paired_choices :
    ∃ e : Choices B i × Choices B j ≃ Choices B (joined i j),
      ∀ u v, pack B (joined i j) (e (u,v)) = joined (pack B i u) (pack B j v) := by
  have hex (p : Choices B i × Choices B j) :
      ∃ w, pack B (joined i j) w = joined (pack B i p.1) (pack B j p.2) := by
    apply pack_intro
    rw [joined,Lists.Cut.join_map]
    rfl
  choose T hT using hex
  have hb : Bijective T := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨u,v⟩ ⟨p,q⟩ h
      have he := (hT (u,v)).symm.trans ((congrArg (pack B _) h).trans (hT (p,q)))
      rw [joined,joined,JointVacuum.join_order,JointVacuum.join_order] at he
      refine Prod.ext (pack_inj B i ?_) (pack_inj B j ?_)
      · funext k
        simpa using congrFun he (Fin.castAdd m k.rev)
      funext k
      simpa using congrFun he (Fin.natAdd n k)
    simp only [Choices,Fintype.card_prod,Fintype.card_pi]
    symm
    change (∏ k, ((fun x => Fintype.card (B x)) ∘ (Lists.Cut.atLength n m).join i j) k) = _
    rw [Lists.Cut.join_map,Lists.Cut.prod_join]
    rfl
  exact ⟨Equiv.ofBijective T hb,fun u v => hT (u,v)⟩

variable (L : ∀ s, B s → E) (c : ∀ s, B s → ℂ)

def branch (u : Choices B i) : Fin n → E := fun k => L (i k) (u k)
def amplitude (u : Choices B i) := ∏ k, c (i k) (u k)

theorem expand_pair (f : (Fin (n+m) → E) → ℂ) :
    (∑ w : Choices B (joined i j), amplitude B (joined i j) c w *
      f (branch B (joined i j) L w)) =
    ∑ u : Choices B i, ∑ v : Choices B j,
      amplitude B i c u * amplitude B j c v *
        f (joined (branch B i L u) (branch B j L v)) := by
  obtain ⟨e,he⟩ := paired_choices B i j
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  let D : (Σ s, B s) → E := fun t => L t.1 t.2
  let W : (Σ s, B s) → ℂ := fun t => c t.1 t.2
  let a := pack B (joined i j) (e (u,v))
  change (∏ k, (W ∘ a) k) * f (D ∘ a) = _
  rw [show a = _ from he u v,joined,Lists.Cut.join_map,Lists.Cut.prod_join,Lists.Cut.join_map]
  rfl

end TensorOS.Cartesian

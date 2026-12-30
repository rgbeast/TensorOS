module

public import TensorOS.Separation

@[expose] public section

/-!
# Slots to the left and right of an active gap

Reversal on the left exchanges the roles of prefixes and suffixes.
The central variable disappears from both schedules.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Gaps
variable {ι : Type} {n m l r : ℕ}

structure Split (p : Marks ι (n+m)) (e : Option (Fin l ⊕ Fin r) ≃ ι) : Prop where
  order : Partition p e
  center : p.pos (e none) = n

namespace Split
variable {p : Marks ι (n+m)} {e : Option (Fin l ⊕ Fin r) ≃ ι} (h : Split p e)

include h in
lemma lt (i : Fin l) : p.pos (e (some (.inl i))) < n := (h.order.1 i).trans_eq h.center
include h in
lemma gt (i : Fin r) : n < p.pos (e (some (.inr i))) := h.center.symm.trans_lt (h.order.2 i)

include h in
lemma sizes : 0 < n ∧ 0 < m := by
  have := p.lower (e none)
  have := p.upper (e none)
  have := h.center
  omega

def earlier : Marks (Fin l) n where
  pos i := n - p.pos (e (some (.inl i)))
  lower i := Nat.sub_pos_of_lt (h.lt i)
  upper i := by have := h.lt i; have := p.lower (e (some (.inl i))); omega
  inj := by
    intro i j he
    dsimp only at he
    have hs := h.lt i
    have ht := h.lt j
    have hq := p.inj (show p.pos (e (some (.inl i))) = p.pos (e (some (.inl j))) by omega)
    exact Sum.inl.inj (Option.some.inj (e.injective hq))

def later : Marks (Fin r) m where
  pos i := p.pos (e (some (.inr i))) - n
  lower i := Nat.sub_pos_of_lt (h.gt i)
  upper i := by have := h.gt i; have := p.upper (e (some (.inr i))); omega
  inj := by
    intro i j he
    dsimp only at he
    have hs := h.gt i
    have ht := h.gt j
    have hq := p.inj (show p.pos (e (some (.inr i))) = p.pos (e (some (.inr j))) by omega)
    exact Sum.inr.inj (Option.some.inj (e.injective hq))

variable [Fintype ι]

lemma pasted (t : ι → ℝ) : Pasted p h.earlier h.later t
    (t ∘ e ∘ some ∘ Sum.inl) (t ∘ e ∘ some ∘ Sum.inr) (t (e none)) := by
  intro j
  rw [Marks.extra,← e.sum_comp,Fintype.sum_option,Fintype.sum_sum_type,h.center]
  have hl (i : Fin l) : n - h.earlier.pos i = p.pos (e (some (.inl i))) := by
    simp only [earlier]
    have := h.lt i
    omega
  have hr (i : Fin r) : n + h.later.pos i = p.pos (e (some (.inr i))) := by
    simp only [later]
    have := h.gt i
    omega
  simp only [hl,hr,comp_apply]

end Split

/-- Rewrite the total arity first. The two sides then use ordinary
Fin.castAdd and Fin.natAdd without transport of the ordered event tuples. -/
lemma size_split (p : Marks ι n) (i : ι) :
    ∃ a b : ℕ, n = a+b ∧ p.pos i = a :=
  ⟨_,_,(Nat.add_sub_of_le (p.upper i).le).symm,rfl⟩

end Gaps

end TensorOS

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap.Pair
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

/-! The exchange of one label and of two equal labels as statements about a table.
They hold for every law and pass to pointwise limits, because their constants depend
only on the number of labels, large-charge/labelexchange.md (4), (5). -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap

open Filter
open scoped Topology

variable {Λ : Type*} [DecidableEq Λ]

/-- A given positive label of the first table changes places with a label of the second. -/
def Multiple (T : Multiset Λ → Multiset Λ → ℝ) : Prop :=
  ∀ (n : ℕ) (D E P M P' M' : Multiset Λ) (x : Λ), x ∈ P →
    D.card + E.card + P.card + M.card + P'.card + M'.card ≤ n →
    T (D + P) (E + M) * T (D + P') (E + M') ≤ n * 4 ^ (n - 2) *
      ((M.map fun y => T (D + P.erase x) (E + M.erase y) *
          T (D + x ::ₘ P') (E + y ::ₘ M')).sum +
        (P'.map fun y => T (D + y ::ₘ P.erase x) (E + M) *
          T (D + x ::ₘ P'.erase y) (E + M')).sum)

/-- Two equal positive labels are taken out together. -/
def Pair (T : Multiset Λ → Multiset Λ → ℝ) : Prop :=
  ∀ (n : ℕ) (P M : Multiset Λ) (x : Λ), P.card + M.card ≤ n →
    T (x ::ₘ x ::ₘ P) M ≤ 16 * (2 ^ (n - 3) * n) ^ 4 *
      (M.map fun y => ((M.erase y).map fun w =>
        T {x, x} {y, w} * T P ((M.erase y).erase w)).sum).sum

variable {T : Multiset Λ → Multiset Λ → ℝ}

theorem Law.isMultiple (h : Law T) : Multiple T := fun _ _ _ _ _ _ _ _ hx hn => h.multiple hx hn

theorem Law.isPair (h : Law T) (h0 : T 0 0 = 1) : Pair T := fun _ _ _ _ hn => h.pair h0 hn

omit [DecidableEq Λ] in
/-- A law read along a map of labels. -/
theorem Law.comap (h : Law T) {Λ' : Type*} (φ : Λ' → Λ) :
    Law fun P M => T (P.map φ) (M.map φ) where
  symm _ _ := h.symm _ _
  nonneg _ _ := h.nonneg _ _
  zero _ _ hc := h.zero _ _ (by simpa only [Multiset.card_map] using hc)
  pos _ _ hc := h.pos _ _ (by simpa only [Multiset.card_map] using hc)
  cross _ _ _ _ _ _ := by simpa only [Multiset.map_cons] using h.cross _ _ _ _ _ _
  uncross _ _ _ _ _ _ := by simpa only [Multiset.map_cons] using h.uncross _ _ _ _ _ _
  slide _ _ _ _ _ _ := by simpa only [Multiset.map_cons] using h.slide _ _ _ _ _ _
  quad _ _ _ _ _ _ := by simpa only [Multiset.map_cons] using h.quad _ _ _ _ _ _

variable {κ : Type*} {l : Filter κ} [l.NeBot] {F : κ → Multiset Λ → Multiset Λ → ℝ}

theorem Multiple.limit (h : ∀ᶠ k in l, Multiple (F k))
    (t : ∀ P M, Tendsto (fun k => F k P M) l (𝓝 (T P M))) : Multiple T :=
  fun n D E P M P' M' x hx hn => le_of_tendsto_of_tendsto ((t _ _).mul (t _ _))
    (((tendsto_multiset_sum M fun _ _ => (t _ _).mul (t _ _)).add
      (tendsto_multiset_sum P' fun _ _ => (t _ _).mul (t _ _))).const_mul _)
    (h.mono fun _ hk => hk n D E P M P' M' x hx hn)

theorem Pair.limit (h : ∀ᶠ k in l, Pair (F k))
    (t : ∀ P M, Tendsto (fun k => F k P M) l (𝓝 (T P M))) : Pair T :=
  fun n P M x hn => le_of_tendsto_of_tendsto (t _ _)
    ((tendsto_multiset_sum M fun y _ => tendsto_multiset_sum (M.erase y) fun _ _ =>
      (t _ _).mul (t _ _)).const_mul _) (h.mono fun _ hk => hk n P M x hn)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap
end

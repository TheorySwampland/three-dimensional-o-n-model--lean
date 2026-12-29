module

public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Choose

/-! Refinement modulo finitely many physical rows. Countably many
precision requirements can be met by increasing a single cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Rows

open Filter

def depth : Filter (ℕ → ℕ) where
  sets := {s | ∃ d : ℕ → ℕ, ∀ k : ℕ → ℕ, d ≤ᶠ[atTop] k → k ∈ s}
  univ_sets := ⟨fun _ => 0,fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨d,hd⟩ h
    exact ⟨d,fun k hk => h (hd k hk)⟩
  inter_sets := by
    rintro s t ⟨d,hd⟩ ⟨e,he⟩
    exact ⟨d ⊔ e, fun k hk =>
      ⟨hd k (hk.mono fun _ hi => le_trans le_sup_left hi),
        he k (hk.mono fun _ hi => le_trans le_sup_right hi)⟩⟩

theorem depth_iff {q : (ℕ → ℕ) → Prop} :
    (∀ᶠ k in depth, q k) ↔ ∃ d : ℕ → ℕ, ∀ k : ℕ → ℕ, d ≤ᶠ[atTop] k → q k := Iff.rfl

theorem depth_ge (d : ℕ → ℕ) : ∀ᶠ k in depth, d ≤ᶠ[atTop] k :=
  depth_iff.mpr ⟨d,fun _ h => h⟩

theorem depth_exists {q : (ℕ → ℕ) → Prop}
    (h : ∀ᶠ k in depth, q k) (d : ℕ → ℕ) : ∃ k, d ≤ k ∧ q k := by
  obtain ⟨e,he⟩ := depth_iff.mp h
  exact ⟨d ⊔ e,le_sup_left,he _ (Eventually.of_forall fun _ => le_sup_right)⟩

instance : depth.NeBot := by
  constructor
  intro h
  have he : ∀ᶠ _ in depth, False := by rw [h]; simp
  exact (depth_exists he 0).choose_spec.2

instance : CountableInterFilter depth where
  countable_sInter_mem S hS hm := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h,Set.sInter_empty]
      exact univ_mem
    obtain ⟨s,rfl⟩ := hS.exists_eq_range h
    have hs (i : ℕ) : ∃ d : ℕ → ℕ, ∀ k : ℕ → ℕ, d ≤ᶠ[atTop] k → k ∈ s i :=
      hm _ (Set.mem_range_self i)
    choose d hd using hs
    let e (i : ℕ) := (Finset.range (i+1)).sup fun j => d j i
    have hde (j : ℕ) : d j ≤ᶠ[atTop] e := by
      filter_upwards [eventually_ge_atTop j] with i hi
      exact Finset.le_sup (f := fun j => d j i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    refine ⟨e,fun k hk => Set.mem_sInter.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    exact hd i k ((hde i).trans hk)

theorem depth_tail {q : ℕ → ℕ → Prop} (h : ∀ᶠ i in atTop, ∀ᶠ j in atTop, q i j) :
    ∀ᶠ k in depth, ∀ᶠ i in atTop, q i (k i) := by
  classical
  let d (i : ℕ) := if hi : ∀ᶠ j in atTop, q i j then (eventually_atTop.mp hi).choose else 0
  refine depth_iff.mpr ⟨d,fun k hk => ?_⟩
  filter_upwards [h,hk] with i hi hki
  exact (eventually_atTop.mp hi).choose_spec _ (by simpa only [d,dite_eq_left hi] using hki)

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end

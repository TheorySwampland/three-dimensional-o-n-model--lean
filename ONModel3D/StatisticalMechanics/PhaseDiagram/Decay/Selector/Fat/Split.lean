module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Neutral
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! A permutation of the marks on both sides of a plane, read on each side. A permutation
which is a single path on both sides is a single cycle, lemma four of decay-vanish.md, section
five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset
open Tube (weight edge degree Tight Neutral)
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The next mark on the same side. -/
def left (σ : Equiv.Perm (V ⊕ W)) (v : V) : Option V := (σ (.inl v)).elim some fun _ => none

def right (σ : Equiv.Perm (V ⊕ W)) (w : W) : Option W := (σ (.inr w)).elim (fun _ => none) some

/-- Every closed set of marks has charge zero. -/
def Quiet {U : Type*} (σ : Equiv.Perm U) (c : U → ZMod 3) : Prop :=
  ∀ A : Finset U, (∀ v ∈ A, σ v ∈ A) → ∑ v ∈ A, c v = 0

variable {σ : Equiv.Perm (V ⊕ W)}

omit [Fintype V] [Fintype W] in
theorem left_eq {v w : V} : left σ v = some w ↔ σ (.inl v) = .inl w := by
  rw [left]
  rcases σ (.inl v) with a | a <;> simp

omit [Fintype V] [Fintype W] in
theorem left_none {v : V} (h : left σ v = none) : ∃ w, σ (.inl v) = .inr w := by
  rw [left] at h
  rcases h1 : σ (.inl v) with a | a
  · rw [h1] at h; exact absurd h (by simp)
  · exact ⟨a, rfl⟩

omit [Fintype V] [Fintype W] in
theorem right_eq {v w : W} : right σ v = some w ↔ σ (.inr v) = .inr w := by
  rw [right]
  rcases σ (.inr v) with a | a <;> simp

omit [Fintype V] [Fintype W] in
theorem left_quiet {c : V → ZMod 3} {c' : W → ZMod 3} (h : Quiet σ (Sum.elim c c')) :
    Neutral (left σ) c := fun A hA => by
  have h1 := h (A.map .inl) fun v hv => by
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    obtain ⟨b, hb, hab⟩ := hA a ha
    exact mem_map.mpr ⟨b, hb, (left_eq.mp hab).symm⟩
  simpa using h1

omit [Fintype V] [Fintype W] in
theorem right_quiet {c : V → ZMod 3} {c' : W → ZMod 3} (h : Quiet σ (Sum.elim c c')) :
    Neutral (right σ) c' := fun A hA => by
  have h1 := h (A.map .inr) fun v hv => by
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    obtain ⟨b, hb, hab⟩ := hA a ha
    exact mem_map.mpr ⟨b, hb, (right_eq.mp hab).symm⟩
  simpa using h1

/-- The edges inside both sides and the edges between them. -/
theorem prod_le {d : V ⊕ W → V ⊕ W → ℝ} {K : ℝ} (hK : 1 ≤ K) (hd : ∀ a b, 0 ≤ d a b)
    (h1 : ∀ v w, (d (.inl v) (.inr w))⁻¹ ≤ K) (h2 : ∀ v w, (d (.inr w) (.inl v))⁻¹ ≤ K) :
    ∏ u, (d u (σ u))⁻¹ ≤ K ^ (Fintype.card V + Fintype.card W) *
      (weight (fun a b => d (.inl a) (.inl b)) (left σ) univ *
        weight (fun a b => d (.inr a) (.inr b)) (right σ) univ) := by
  have h3 (v : V) : (d (.inl v) (σ (.inl v)))⁻¹ ≤
      K * edge (fun a b => d (.inl a) (.inl b)) (left σ) univ v := by
    rw [edge, left]
    rcases σ (.inl v) with a | a
    · simpa using le_mul_of_one_le_left (inv_nonneg.mpr (hd _ _)) hK
    · simpa using h1 v a
  have h4 (v : W) : (d (.inr v) (σ (.inr v)))⁻¹ ≤
      K * edge (fun a b => d (.inr a) (.inr b)) (right σ) univ v := by
    rw [edge, right]
    rcases σ (.inr v) with a | a
    · simpa using h2 a v
    · simpa using le_mul_of_one_le_left (inv_nonneg.mpr (hd _ _)) hK
  rw [Fintype.prod_sum_type]
  refine (mul_le_mul (prod_le_prod₀ (fun v _ => inv_nonneg.mpr (hd _ _)) fun v _ => h3 v)
    (prod_le_prod₀ (fun v _ => inv_nonneg.mpr (hd _ _)) fun v _ => h4 v)
    (prod_nonneg fun v _ => inv_nonneg.mpr (hd _ _))
    (prod_nonneg fun v _ => (inv_nonneg.mpr (hd _ _)).trans (h3 v))).trans_eq ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, card_univ, weight,
    weight, pow_add]
  ring

omit [Fintype W] in
theorem exists_exit (h : Tight (left σ) univ) : ∃ v w, σ (.inl v) = .inr w := by
  by_contra hn
  push Not at hn
  have h1 : degree (left σ) univ = Fintype.card V := by
    rw [degree, ← card_univ, card_eq_sum_ones]
    refine sum_congr rfl fun v _ => ?_
    rcases h2 : left σ v with _ | w
    · obtain ⟨w, hw⟩ := left_none h2
      exact absurd hw (hn v w)
    · rw [Tube.inner, h2]; simp
  have := h.1
  rw [h1, card_univ] at this
  omega

omit [Fintype W] in
theorem left_same (h : Tight (left σ) univ) (v w : V) : σ.SameCycle (.inl v) (.inl w) := by
  have h1 := h.2 v (mem_univ v) w (mem_univ w)
  induction h1 with
  | rel a b hab => exact ⟨1, by rw [zpow_one]; exact left_eq.mp hab⟩
  | refl a => exact .refl _ _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

omit [Fintype V] in
theorem right_same (h : Tight (right σ) univ) (v w : W) : σ.SameCycle (.inr v) (.inr w) := by
  have h1 := h.2 v (mem_univ v) w (mem_univ w)
  induction h1 with
  | rel a b hab => exact ⟨1, by rw [zpow_one]; exact right_eq.mp hab⟩
  | refl a => exact .refl _ _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- One path on each side is one cycle. -/
theorem same_of_tight (hl : Tight (left σ) univ) (hr : Tight (right σ) univ) (a b : V ⊕ W) :
    σ.SameCycle a b := by
  obtain ⟨v, w, hvw⟩ := exists_exit hl
  have h1 : σ.SameCycle (.inl v) (.inr w) := ⟨1, by rw [zpow_one]; exact hvw⟩
  have h2 (v' : V) (w' : W) : σ.SameCycle (.inl v') (.inr w') :=
    (left_same hl v' v).trans (h1.trans (right_same hr w w'))
  rcases a with a | a <;> rcases b with b | b
  exacts [left_same hl a b, h2 a b, (h2 b a).symm, right_same hr a b]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end

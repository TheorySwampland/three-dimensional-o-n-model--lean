module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.CutBox
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond.Path

/-! A signed crossing of the middle annulus leaves a representative in
each local record. Including all bonds of a larger finite free graph
keeps those representatives connected in their colour. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Ring (inner radius)
open Wall (Geometry active scale)
open Bond (Sample labels record)
open Colour (Leg)

variable {B K n : ℕ} {p : Wall.Pair} {ω : Sample} {k : Leg} {Λ : Finset Site}

/-- On a nearest-neighbour path, the two endpoints are on opposite
rims, with one lattice layer allowed for rounding. -/
def Crossing (B K n : ℕ) (k : Leg) (ω : Sample) : Prop :=
  ∃ x ∈ annulus B K n, ‖x‖ ≤ inner B K * n / B + 1 ∧ Bond.signed k x ω.1 ∧
    ∃ y ∈ annulus B K n, (B : ℝ) * n ≤ ‖y‖ + 1 ∧
      labels (annulus B K n) ω k.1 x = labels (annulus B K n) ω k.1 y

def miss (B K n : ℕ) (j : Bool × Bool) : Set Sample :=
  {ω | Crossing B K n (finTwoEquiv.symm j.1, j.2) ω}ᶜ

theorem measurable_crossing (B K n : ℕ) (k : Leg) :
    MeasurableSet {ω | Crossing B K n k ω} := by
  simp only [Crossing, Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iUnion fun x => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((Bond.measurable_signed k x).inter ?_))
  exact MeasurableSet.iUnion fun y => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (measurableSet_eq_fun
      (Bond.measurable_labels _ _ _) (Bond.measurable_labels _ _ _)))

theorem measurable_miss (B K n : ℕ) (j : Bool × Bool) :
    MeasurableSet (miss B K n j) := (measurable_crossing _ _ _ _).compl

theorem through (hg : Geometry p B K n) (hΛ : annulus B K n ⊆ Λ)
    (hs : ∀ i e, ω.2 i e = true → 0 < (ω.1 e.1).val i * (ω.1 (target e)).val i)
    (h : Crossing B K n k ω) :
    Colour.Through (record (active B K n false) (inner B K) n ω)
      (record (active B K n true) 1 n ω) (labels Λ ω) k := by
  obtain ⟨x, _, hx, hk, y, _, hy, he⟩ := h
  have hb : (3 : ℝ) ≤ B := by
    have := hg.collar
    exact_mod_cast (show 3 ≤ B by omega)
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hg.fits.outer_steps
  have ht := inner_steps hg
  have hx' : ‖x‖ ≤ inner B K * n := by
    have hv := div_le_div_of_nonneg_left (show 0 ≤ inner B K * n by linarith only [ht])
      zero_lt_two (show (2 : ℝ) ≤ B by linarith only [hb])
    linarith only [ht, hx, hv]
  have hy' : (n : ℝ) < ‖y‖ := by
    linarith only [hy, hn, mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) n)]
  have hi : y ∉ active B K n false := by
    intro hm
    have hu := protected_inner hg.collar hg.fits
      (show ‖y‖ ≤ B * inner B K * n + 1 from (Finset.mem_filter.mp hm).2.2)
    exact hy'.not_ge (hu.trans (radius_lt hg).le)
  have ho : x ∉ active B K n true := by
    intro hm
    have hu := protected_outer hg.collar hg.size hg.fits
      (show (n : ℝ) / B ≤ ‖x‖ + 1 by simpa [scale] using (Finset.mem_filter.mp hm).2.1)
    have hK : (1 : ℝ) ≤ K := by
      have := hg.size
      exact_mod_cast (show 1 ≤ K by omega)
    have hr := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (radius B K n)) hK
    linarith only [hu, hx', inner_small hg, hr, ht]
  have htn := (inner_small hg).trans (radius_lt hg)
  obtain ⟨u,hu,hu'⟩ := Bond.active_of_cross (t := inner B K)
    hs (sites_subset hg false) (one_le_two.trans ht) hx' (htn.trans hy') (.inr hi) hk he
  obtain ⟨v,hv,hv'⟩ := Bond.active_of_cross (t := 1)
    hs (sites_subset hg true) (by simpa using (one_le_two.trans hn))
    (by simpa using hx'.trans htn.le) (by simpa using hy') (.inl ho) hk he
  exact ⟨u, hu, v, hv, Bond.connected_mono hΛ (hu'.trans hv'.symm)⟩

theorem through_of_not_miss (hg : Geometry p B K n) (hΛ : annulus B K n ⊆ Λ)
    (hs : ∀ i e, ω.2 i e = true → 0 < (ω.1 e.1).val i * (ω.1 (target e)).val i)
    (h : ω ∉ miss B K n (finTwoEquiv k.1, k.2)) :
    Colour.Through (record (active B K n false) (inner B K) n ω)
      (record (active B K n true) 1 n ω) (labels Λ ω) k := by
  apply through hg hΛ hs
  simpa only [miss, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Equiv.symm_apply_apply,
    Prod.mk.eta] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
end

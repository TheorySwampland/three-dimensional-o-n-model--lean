module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Form

/-! Both noise coefficients and the underlying corrected tables are compatible under
selection of any slots. Interchanging the two sides preserves the tables and exchanges
the homogeneous corrections, positive/companion.md (3), (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record)
open Pair (Natural Form turn piece firstThree value)

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
  (Q : V → Ω → ℝ) (k : Fin K) (ξ : Record K)

/-- The complete replies, before restriction to degrees one to three. -/
def responses (r : Ω → ℝ) : Form V := fun a b => T.replySeries Q k ξ a b r

/-- The replies to the report. -/
def reports : Form V := T.responses Q k ξ (T.signal k ξ)

/-- The unnormalized noise shifted on one side. -/
def shiftHeat (s : Bool) : Form V :=
  T.heatSeries Q k ξ + piece s 3 (T.reports Q k ξ) * T.pairSeries Q k ξ

/-- Inserting the response on the other side, for the cross drift. -/
def otherHeat : Form V := firstThree false (T.reports Q k ξ) * T.pairSeries Q k ξ

omit [MeasurableSpace Ω] in
theorem slots_map (a b : Entry V) {r s : ℕ} (i : Fin r ↪ Fin a.1) (j : Fin s ↪ Fin b.1) :
    slots Q a b ∘ i.sumMap j = slots Q ⟨r,a.2 ∘ i⟩ ⟨s,b.2 ∘ j⟩ := by
  funext x
  rcases x with x | x <;> rfl

omit [MeasurableSpace Ω] in
theorem slots_turn (a b : Entry V) :
    slots Q b a ∘ (Equiv.sumComm _ _).toEmbedding = slots Q a b := by
  funext x
  rcases x with x | x <;> rfl

theorem natural_pair : Natural (T.pairSeries Q k ξ) := by
  intro a b r s i j
  simp only [pairSeries, double, pull_corrected _ _ _ (Pair.map_pure i j), Low.moments_pull, slots_map]

theorem turn_pair : turn (T.pairSeries Q k ξ) = T.pairSeries Q k ξ := by
  funext a b
  simp only [turn, pairSeries, double, pull_corrected _ Table.Partition.Pure Table.Partition.Pure
    (fun B => pure_swap B), Low.moments_pull, slots_turn]

theorem natural_heat : Natural (T.heatSeries Q k ξ) := by
  intro a b r s i j
  simp only [heatSeries, pull_noiseTerm _ _ _ (Pair.map_pure i j), Low.moments_pull, slots_map]

theorem turn_heat : turn (T.heatSeries Q k ξ) = T.heatSeries Q k ξ := by
  funext a b
  simp only [turn, heatSeries, pull_noiseTerm _ Table.Partition.Pure Table.Partition.Pure
    (fun B => pure_swap B), Low.moments_pull, slots_turn]

theorem natural_responses (u : Ω → ℝ) : Natural (T.responses Q k ξ u) := by
  intro a b r s i j
  simp only [responses, replySeries, pull_slope, Low.moments_pull, slots_map]

theorem turn_responses (u : Ω → ℝ) : turn (T.responses Q k ξ u) = T.responses Q k ξ u := by
  funext a b
  simp only [turn, responses, replySeries, pull_slope, Low.moments_pull, slots_turn]

theorem natural_reports : Natural (T.reports Q k ξ) :=
  T.natural_responses Q k ξ _

theorem turn_reports : turn (T.reports Q k ξ) = T.reports Q k ξ :=
  T.turn_responses Q k ξ _

theorem natural_shiftHeat (s : Bool) : Natural (T.shiftHeat Q k ξ s) :=
  (T.natural_heat Q k ξ).add (((T.natural_reports Q k ξ).piece s 3).mul (T.natural_pair Q k ξ))

theorem turn_shiftHeat (s : Bool) : turn (T.shiftHeat Q k ξ s) = T.shiftHeat Q k ξ (!s) := by
  have h (F G : Form V) : turn (F + G) = turn F + turn G := rfl
  rw [shiftHeat, h, Pair.turn_mul, Pair.turn_piece, turn_reports, turn_heat, turn_pair, shiftHeat]

theorem natural_otherHeat : Natural (T.otherHeat Q k ξ) :=
  ((T.natural_reports Q k ξ).firstThree false).mul (T.natural_pair Q k ξ)

theorem reports_empty {k : Fin K} {ξ : Record K} (hm : T.mass k.val ξ ≠ 0) (a b : Entry V) :
    T.reports Q k ξ a b ∅ = 0 :=
  slope_empty ((moments_empty _ _ _).trans (mean_one hm)) (moments_empty _ _ _)

/-- The symmetry required by the rise of the frozen rows. -/
theorem pairTable_perm (k : ℕ) (r : ℕ) (π : Equiv.Perm (Fin r)) (x : Fin r → V) (b : Entry V) :
    T.pairTable Q k ξ ⟨r,x ∘ π⟩ b = T.pairTable Q k ξ ⟨r,x⟩ b := by
  simp only [pairTable, reading, third_equiv]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk
end

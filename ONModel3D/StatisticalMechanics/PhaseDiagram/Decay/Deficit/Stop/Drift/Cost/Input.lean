module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pure.One
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Charge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Small
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Cost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Twin

/-! The common inputs for the actual paired observation. The energy bound is for
the entire extra signal up to the stop. See positive/insert.md (1)–(4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory
open Ladder.Pair (Form value Natural)
open Ladder.Lift (price block sheet)
open LowSplit (power rate fractionPower)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R d n n' : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w : ℝ}
  {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
  {Λ : Scale ↥(slab s w R)} {p δ B C A E a b c c' D D' : ℝ}
  {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}
  {I I' : Mark R} {P : LowSplit S Q site m Λ p δ B a}

/-- Time-indexed pair coefficients, before applying labels and endpoint weights. -/
abbrev PairStream (V : Type) (K : ℕ) :=
  Fin K → Record K → Entry V → Entry V → ℝ

/-- The shared hypotheses of the paired estimates. The provisional noise bound is needed
only after estimating the upward derivative remainder. -/
structure Inputs (P : LowSplit S Q site m Λ p δ B a) (J ℓ : ℕ)
    (v : Fin K → Record K → Ω → ℝ) (g : Fin K → Record K → ℝ) (C E : ℝ) : Prop where
  layout : Layout Λ J ℓ δ
  horizon : K ≤ m^2
  count : 0 < m
  moment : 2 ≤ p
  reserve : 100 ≤ p*δ
  provisional : 1 ≤ B
  coefficient : 1 ≤ C
  nonneg : 0 ≤ a
  small : a ≤ 1
  energy : 0 ≤ E
  budget : price Λ * E ≤ a
  charges : P.Charges a
  majorants : Majorants S Q site m J Λ p δ B C
  tame : ∀ j ξ, Walk.Tame μ (v j ξ)
  signal : ∀ j ξ ω, T.signal j ξ ω = T.raw j ξ ω + v j ξ ω
  raw : ∀ j ξ ω, T.raw j ξ ω = g j ξ * Q (site j) ω
  paid : ∀ ξ, ∑ j : Fin K with j.val < S.time ξ, T.mean j.val ξ (fun ω => v j ξ ω ^ 2) ≤ E^2

namespace Inputs

variable (h : Inputs P J ℓ v g C E)

include h

theorem one : 1 ≤ p := by linarith [h.moment]

theorem positive : 0 < p := by linarith [h.moment]

theorem common : 0 ≤ C := by linarith [h.coefficient]

theorem provisional_nonneg : 0 ≤ B := by linarith [h.provisional]

theorem energy_le : E ≤ a :=
  (le_mul_of_one_le_left h.energy h.layout.rank.one_le_price).trans h.budget

theorem shift_le (ξ : Record K) :
    ∑ j, S.shiftSize v j ξ ^ 2 ≤ E^2 := by
  refine le_trans ?_ (h.paid ξ)
  rw [sum_filter]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j.val < S.time ξ
  · rw [Low.Stop.shiftSize,Low.upTo_of_lt hj,ite_eq_left hj]
    exact T.mean_abs_sq_le (h.tame j ξ) (S.good ξ j hj).1
  · simp [Low.Stop.shiftSize,Low.upTo_of_ge hj,hj]

theorem variance_le (ξ : Record K) (j : Fin K) (hj : j.val < S.time ξ) :
    √(T.mean j.val ξ (fun ω => v j ξ ω ^ 2)) ≤ E := by
  rw [Real.sqrt_le_iff]
  exact ⟨h.energy,(single_le_sum (f := fun i : Fin K => T.mean i.val ξ (fun ω => v i ξ ω ^ 2))
    (fun _ _ => T.mean_nonneg fun _ => sq_nonneg _) (mem_filter.mpr ⟨mem_univ _,hj⟩)).trans (h.paid ξ)⟩

theorem shift_known (j : Fin K) : Report.Known j.val (v j) := by
  intro ξ ξ' h'
  funext ω
  have h₁ : T.signal j ξ ω = T.signal j ξ' ω := T.signal_known j ω ξ ξ' h'
  have h₂ : T.raw j ξ ω = T.raw j ξ' ω := T.raw_known j ω ξ ξ' h'
  rw [h.signal,h.signal,h₂] at h₁
  exact add_left_cancel h₁

end Inputs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end

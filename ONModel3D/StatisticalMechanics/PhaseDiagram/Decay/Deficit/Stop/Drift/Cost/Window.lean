module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Lower
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Paid

/-! The old-window bound for either carried observation. An additional weak
first-slot restriction is removed by a supremum before taking the moment.
See positive/insert.md (7). -/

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

theorem Stacked.bands {F : PairStream ↥(slab s w R) K}
    (h : Stacked S site m J Λ p δ B c F) (hr : Layout Λ J ℓ δ) (hp : 1 ≤ p)
    (hp' : 8 ≤ p*δ) (hB : 0 ≤ B) (hc : 0 ≤ c) (I' : Mark R) :
    ∃ y : Record K → ℝ, One S.chance.tree p δ B (24*c) I' y ∧
      ∀ ξ, Lift.Bands Λ ℓ (fun I =>
        Lift.pulse site m J Λ I (carry S site m J Λ (I'.label s w) F ξ))
        (y ξ) (2*LowSplit.power) := by
  let X (I : Mark R) := stackFee S site m J Λ I I' F
  have h₁ := two_envelope (X := X) hp hr.positive.le hp' hB hc (fun I => h I I')
  have hδ := hr.positive
  have h₂ : 2 * (4:ℝ)^(δ/4) ≤ 8 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) (by linarith : δ/4 ≤ δ/2))
      zero_le_two).trans hr.price
  refine ⟨_,(h₁.scale (by linarith) (by positivity : 0 ≤ 2*(4:ℝ)^(δ/4))).mono hB ?_,fun ξ => ?_⟩
  · exact (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 3*c)).trans_eq (by ring)
  · refine (Lift.marked_pulse _ _ _ _ _).of_marks hr.rank hr.height hr.coord
      (by positivity) hr.older fun I => ?_
    rw [carry_pulse]
    exact le_envelope δ X I ξ

theorem known_reports (T : Walk μ K) (Q : ↥(slab s w R) → Ω → ℝ) (j : Fin K) :
    Report.Known j.val (T.reports Q j) := by
  intro ξ ξ' h
  funext x y
  simp only [Walk.reports,Walk.responses,Walk.replySeries,T.known_mean j.val h,
    Low.signal_known T h]

theorem known_pairSeries (T : Walk μ K) (Q : ↥(slab s w R) → Ω → ℝ) (j : Fin K) :
    Report.Known j.val (T.pairSeries Q j) := by
  intro ξ ξ' h
  funext x y
  simp only [Walk.pairSeries,Walk.double,T.known_mean j.val h,T.known_wide j.val h]

theorem known_shiftHeat (T : Walk μ K) (Q : ↥(slab s w R) → Ω → ℝ) (j : Fin K) :
    Report.Known j.val fun ξ => value (T.shiftHeat Q j ξ true) := by
  intro ξ ξ' h
  have he : T.heatSeries Q j ξ = T.heatSeries Q j ξ' := by
    have h₁ : T.raw j ξ = T.raw j ξ' := funext fun ω => T.raw_known j ω ξ ξ' h
    funext x y
    simp only [Walk.heatSeries,Walk.drift,T.known_mean j.val h,T.known_wide j.val h,
      Low.signal_known T h,h₁]
  simp only [Walk.shiftHeat,known_reports T Q j ξ ξ' h,known_pairSeries T Q j ξ ξ' h,he]

theorem known_otherHeat (T : Walk μ K) (Q : ↥(slab s w R) → Ω → ℝ) (j : Fin K) :
    Report.Known j.val fun ξ => value (T.otherHeat Q j ξ) := by
  intro ξ ξ' h
  simp only [Walk.otherHeat,known_reports T Q j ξ ξ' h,known_pairSeries T Q j ξ ξ' h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Screening
import Mathlib.Tactic.Positivity

/-! Simultaneous transfer to both histories. A single
positive annulus estimate is used throughout. The prefactor is
uniform over the letter laws and the schedule of disclosures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield

open Finset MeasureTheory Reference StatisticalMechanics
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Tier (Route)
open Real (exp log)
open scoped Classical

variable {F C A Y Z : Type} {V U W I S : Finset Site} {i : Site}
    {m n N : ℕ} {d D κ : ℝ}

open Carrier.Balance (Marginals InteriorCost Schedule routeScreen Screened)
open Carrier.Tier (kernel_floor)

variable [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

private theorem route (hd : 0 < d) (hD : 0 < D) (r : Route A F) (hκ : 0 < κ) :
    ∃ B > (0:ℝ), ∀ B' ≥ B, ∀ {P : Marginals F} {p : Letters F}, Source P p κ →
      Across d D r p → ∀ (μ : Schedule) (N : ℕ), routeScreen μ N (d/2) (2*B') r (P N) := by
  induction r generalizing κ with
  | last K =>
    obtain ⟨ρ,hρ,hK⟩ := kernel_floor K
    obtain ⟨B,hB,h⟩ := payment hd hD (κ*ρ)
    refine ⟨B,hB,?_⟩
    intro B' hb P p hp hw μ N
    have hl := Trace.linked K p
    have ht : InteriorCost P K (d/2) B' :=
      interior (hp.joint hl hρ hK) (hw _ _ hl) (mul_pos hκ hρ) (h B' hb)
    exact InteriorCost.stage ht hp.coherent (half_pos hd).le (hB.le.trans hb) μ N
  | next K r ih =>
    obtain ⟨ρ,hρ,hK⟩ := kernel_floor K
    obtain ⟨B,hB,h⟩ := payment hd hD (κ*ρ)
    obtain ⟨C,hC,h'⟩ := ih hρ
    refine ⟨max B C,hB.trans_le (le_max_left _ _),?_⟩
    intro B' hb P p hp hw μ N
    obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp hb
    have hl := Trace.linked K p
    obtain ⟨hw₁,hw₂⟩ := hw _ _ hl
    have ht : InteriorCost P K (d/2) B' :=
      interior (hp.joint hl hρ hK) hw₁ (mul_pos hκ hρ) (h B' hb₁)
    exact ⟨InteriorCost.stage ht hp.coherent (half_pos hd).le (hB.le.trans hb₁) μ N,
      h' B' hb₂ (hp.next hl hρ hK) hw₂ μ N⟩

theorem transfer (r : Route A (Word A m)) (hd : 0 < d) (hD : 0 < D) (hκ : 0 < κ) :
    ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∀ p : Letters A, Homogeneous p → Lower p κ →
      Complete r p d D → Trace.Shielded r p c B ∧
        ∀ (hp : Trace.Strict p) (μ : Schedule), Screened μ r p hp c B := by
  obtain ⟨B,hB,h⟩ := route hd hD r (pow_pos hκ (box m).card)
  obtain ⟨C,hC,h'⟩ := payment hd hD κ
  have hb : 0 < max B C := hB.trans_le (le_max_left _ _)
  refine ⟨d/2,half_pos hd,2*max B C,by positivity,fun p hh hl hw => ?_⟩
  exact ⟨hw.shielded ((h' _ (le_max_right _ _)).decay hD hb),
    fun hp μ => h _ (le_max_left _ _) (blocks hp hh hl m) (hw _ (Trace.cells_pack p m)) μ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Distance.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The projection of a joint density onto one magnetic record keeps
the entire opposite observation. The approximation alphabet and
prediction tolerance are fixed before the row or the temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Distance

open Planar.Recovery
open Recovery.Block.Compact (Joint)
open Recovery.Block.Distance (Gap)
open Recovery.Block.Variation (project)
open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Cell (information)
local notation "Ω" => SpinConfiguration 2

variable {A B : ℕ → Set Site} {t : ℕ → Length.Band} {S : LatticeFamily}
    {z a : ℕ → Spacing} {b : ℕ → Cut} {ε : ℝ}

theorem One.projected (h : One A B (fun i => XY.freeState (t i)) S z a b)
    (hS : IsRawField S) (hg : Gap A B) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
      let μ := (XY.freeState (t i)).toMeasure
      ∃ K : Ω × Ω → ℝ, Joint μ (information (A i)) (information (B i)) K ∧
        (∫ q, |K q - project μ (sample S z a b j i) K q| ∂μ.prod μ) ≤ ε := by
  obtain ⟨M,r,hr⟩ := hg
  obtain ⟨_,_,ha⟩ := Block.Compact.uniform_all M
  obtain ⟨N,hN⟩ := ha (ε/8) (by positivity)
  let η := ε / (8 * (N + 1))
  have hη : 0 < η := by unfold η; positivity
  have hz : η * (8 * (N + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [h.predict hS η hη] with j hj
  filter_upwards [hj,hr] with i hi hi'
  obtain ⟨⟨K,hK⟩,hk⟩ := hN (t i) (r i) hi'.1 (A i) (B i) hi'.2.1 hi'.2.2
  refine ⟨K,hK,(Recovery.Block.Variation.one (Cell.information_le _) (Cell.information_le _)
    hK (measurable hS z a b j i) hi (hk K hK).2).trans ?_⟩
  linarith only [hz,he,hη]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Distance

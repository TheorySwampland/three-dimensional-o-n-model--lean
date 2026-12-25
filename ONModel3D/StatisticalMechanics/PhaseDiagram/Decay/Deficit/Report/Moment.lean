module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Law

/-! The square function inequalities in the moment norms of a protocol. The constant depends
on the exponent only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {K : ℕ} {E : Type}

/-- The square function of a martingale. -/
def variation [NormedAddCommGroup E] (d : Fin K → Record K → E) (ξ : Record K) : ℝ :=
  Real.sqrt (∑ i, ‖d i ξ‖ ^ 2)

theorem abs_variation_rpow [NormedAddCommGroup E] (d : Fin K → Record K → E) (ξ : Record K)
    (p : ℝ) : |variation d ξ| ^ p = (∑ i, ‖d i ξ‖ ^ 2) ^ (p/2) := by
  have h : 0 ≤ ∑ i, ‖d i ξ‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [variation, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul h]
  congr 1
  ring

/-- The square function inequalities for the laws of protocols, in both directions. -/
theorem Protocol.norm_square {p : ℝ} (hp : 2 ≤ p) : ∃ C > 0, ∀ {V Ω : Type} [MeasurableSpace Ω]
    {K : ℕ} (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : Fin K → Record K → E),
    Regular q μ → Difference (P.law q μ fun _ _ => 1) d →
      P.norm q μ p (maximal d) ≤ C * P.norm q μ p (variation d) ∧
        P.norm q μ p (variation d) ≤ C * P.norm q μ p fun ξ => ‖partialSum d K ξ‖ := by
  obtain ⟨C, hC, h⟩ := square_function hp
  refine ⟨C ^ (1/p), Real.rpow_pos_of_pos hC _, fun {V Ω} _ {K} P q μ _ E _ _ d hq hd => ?_⟩
  have hw := P.law_nonneg (μ := μ) (G := fun _ _ => 1) hq fun _ _ => zero_le_one
  have hp' : 0 ≤ 1/p := by positivity
  have h0 (X : Record K → ℝ) : 0 ≤ P.mean q μ fun ξ => |X ξ| ^ p := by
    rw [P.mean_law]
    exact Finset.sum_nonneg fun ξ _ => mul_nonneg (hw ξ) (by positivity)
  have hm (X Y : Record K → ℝ) (hXY : (P.mean q μ fun ξ => |X ξ| ^ p) ≤
      C * P.mean q μ fun ξ => |Y ξ| ^ p) : P.norm q μ p X ≤ C ^ (1/p) * P.norm q μ p Y := by
    rw [Protocol.norm, Protocol.norm, ← Real.mul_rpow hC.le (h0 Y)]
    exact Real.rpow_le_rpow (h0 X) hXY hp'
  obtain ⟨h1, h2⟩ := h K E _ d hw hd
  refine ⟨hm _ _ ?_, hm _ _ ?_⟩
  · simpa only [P.mean_law, abs_variation_rpow, abs_of_nonneg (maximal_nonneg d)] using h1
  · simpa only [P.mean_law, abs_variation_rpow, abs_norm] using h2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end

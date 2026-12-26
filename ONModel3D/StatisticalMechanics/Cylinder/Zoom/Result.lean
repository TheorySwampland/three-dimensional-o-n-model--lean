module

public import ONModel3D.StatisticalMechanics.Cylinder.Zoom.Tail
public import ONModel3D.StatisticalMechanics.Cylinder.Zoom.Error
import Mathlib.Tactic

/-! Transfer the angular integral to the Gaussian experiment at the exact heat-trace scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Zoom

open MeasureTheory Set Filter Rotor Chart Direction
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+} {β ρ C b ε : ℝ} {r : ℕ}

theorem transfer (hρ : 0 < ρ) (hr : 0 < r) (hA : Shape.Asymptotic N β ρ)
    (hC : 0 < C) (hb : 0 < b) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L in Shape.widths,
      ∀ (F : Spin N → ℂ) (G : Field N → ℂ), StronglyMeasurable F → StronglyMeasurable G →
      (∀ s, ‖F s‖ ≤ C * Real.exp (-b * L.val * dist s (north N) ^ 2)) →
      (∀ a, ‖G a‖ ≤ C) →
      (∀ a, ‖a‖ ≤ R → ‖F (point L a) -
        (Real.exp (-ρ * (∑ i, a i ^ 2) / (2 * r) - Shape.d N * Shape.B r) : ℂ) * G a‖ ≤ δ) →
      ‖(Shape.theta N L β r : ℂ) * (∫ s, F s ∂sphereLaw N) - ∫ a, G a ∂law N r ρ‖ < ε := by
  let m := multiplier N ρ r
  have hm : 0 < m := multiplier_pos N hρ hr
  have he' : 0 < ε / 8 := by positivity
  let η := ε / 8 / (m + 1)
  have hη : 0 < η := by unfold η; positivity
  have hη' : (m + 1) * η = ε / 8 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨B, hB, ht⟩ := Chart.truncate (E := ℂ) N hC.le hb hη
  obtain ⟨R, hBR, hg⟩ := ((eventually_ge_atTop B).and (gaussian_trim N hρ hr C he')).exists
  obtain ⟨δ, hd, heδ⟩ := exists_tolerance N R hη
  refine ⟨R, hB.trans_le hBR, δ, hd, ?_⟩
  filter_upwards [(ht R hBR).filter_mono Shape.widths_le, ratioTheta_bound hρ hr hA,
    ratioTheta_error hρ hr hA he' (C * capacity N R)] with L hL hq hq'
  intro F G hF hG hf hG' ha
  have hbF := Chart.bound hC.le hb hf
  have hu := (compact_error (L := L) (ρ := ρ) (r := r) hF hG hbF ha).trans_lt heδ
  rw [theta_mul]
  exact combine hm he hη' hq hq' (hL F hF hf) (compact_bound hbF L R) hu (hg G hG hG')

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Zoom
end

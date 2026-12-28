module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Threshold

/-! A uniform fourth-moment deficit at the measured radius follows
from the two-end curvature bound and one axial lower bound there.
This applies to the varying-temperature rows and to the critical
free state at all sufficiently large integer radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)
open NonGaussian.Mesh (boxVariance boxDeficit)
open NonGaussian.Threshold (boxDensity betaChi_pos)
open Newton.Deficit

variable {D p A c : ℝ}

/-- A single good radius suffices. No regularity of the next radius
or of the previous history is required in this estimate. -/
theorem gap_of_axial (ht : Current.BoundedTwist) (hc : 0 < c) :
    ∃ ε > (0 : ℝ), ∀ β : Band, ∀ R : ℕ, 64 ≤ R →
      c * boxDensity (XY.freeState β) R ≤ axial (XY.freeState β) R →
        ε ≤ NonGaussian.Charge.gap (XY.freeState β) R := by
  obtain ⟨C,hC,hb⟩ := ht
  have hf := fraction_pos hc
  refine ⟨fraction c ^ 2 / (48 * C),by positivity,?_⟩
  intro β R hR hl
  have hr : 2 ≤ R / 32 := by omega
  have hp : 0 < NonGaussian.boxSum (XY.freeState β) R := positive (in_band β.property) _
  have hv : 0 < boxVariance (XY.freeState β) R :=
    lt_of_lt_of_le (by positivity) ((input β).boxVariance_lower R)
  have h₁ := fraction_le β hR hc hl
  have h₂ := square_le β (Cut.box_subset (by omega : R/32 ≤ R))
    (show shell (R/32) ⊆ box R from Finset.sdiff_subset.trans
      (Cut.box_subset (by omega : 8 * (R/32) ≤ R))) (Finset.Subset.refl _)
    (fun _ hx => (Finset.mem_sdiff.mp hx).2) hr hC (hb _ (by omega))
    ((mul_pos hf hv).trans_le h₁)
  have h₃ := (pow_le_pow_left₀ (mul_pos hf hv).le h₁ 2).trans h₂
  rw [gap_eq β (by omega : 0 < R)]
  field_simp
  linarith only [h₃]

theorem Density.windowGap (h : Density D c) (hc : 0 < c) (ht : Current.BoundedTwist) :
    WindowGap D := by
  obtain ⟨ε,hε,hg⟩ := gap_of_axial ht hc
  refine ⟨ε,hε,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (by decide : (1 : ℕ) < 2)).eventually (eventually_ge_atTop 64)] with j hj
  intro β hw
  exact hg β _ hj (h β β.property _ (by omega) (by simpa using hw))

theorem Lower.windowGap (h : Lower D p A) (hp : 1 ≤ p) (ht : Current.BoundedTwist) :
    WindowGap D := by
  obtain ⟨N,d,hd,he⟩ := h.axial hp
  obtain ⟨ε,hε,hg⟩ := gap_of_axial ht hd
  refine ⟨ε,hε,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (by decide : (1 : ℕ) < 2)).eventually (eventually_ge_atTop (max N 64))] with j hj
  intro β hw
  exact hg β _ ((le_max_right ..).trans hj) (he β β.property j ((le_max_left ..).trans hj) hw)

theorem Wire.Input.windowGap (h : Wire.Input) (ht : Current.BoundedTwist) : WindowGap D := by
  obtain ⟨d,hd,he⟩ := h.density D
  exact he.windowGap hd ht

theorem Wire.Input.critical_gap (h : Wire.Input) (ht : Current.BoundedTwist)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε > (0 : ℝ), ∀ R : ℕ, 64 ≤ R → ε ≤ NonGaussian.Charge.gap ν R := by
  rw [free_unique hν (XY.freeState_free betaChi_pos.le)]
  let β : Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  obtain ⟨d,hd,he⟩ := h.density 0
  obtain ⟨ε,hε,hg⟩ := gap_of_axial ht hd
  refine ⟨ε,hε,fun R hR => hg β R hR ?_⟩
  exact he betaChi β.property R (by omega) (by rw [m_betaChi,mul_zero])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

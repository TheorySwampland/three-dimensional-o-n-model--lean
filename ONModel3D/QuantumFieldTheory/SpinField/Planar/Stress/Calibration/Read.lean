module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio

/-!
# Coefficients extracted from a calibrated pair of templates

The ratio limit holds for all admissible probes. It also identifies a
coefficient when two calibrations use the same base and different extensions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Calibrated

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
  {z : Spacing → Spacing} {D D' : Calibration} {c : Part} {X Y : Observable}

/-- Every admissible coefficient is the limit of the measured antipodal ratios. -/
theorem tendsto_ratio (h : Calibrated ν Δ B z D) (hX : Admissible c X) :
    Tendsto (fun n => antipodal ν Δ c X n / D.factor c n) atTop (𝓝 (D.coefficient c X)) := by
  obtain ⟨η, hη, H⟩ := h
  obtain ⟨hp, _, hs, _, _, _, _, he⟩ := H c
  have hsave : PowerSaving ν Δ c (template Δ B z (D.base c) (polarization c))
      (D.factor c) η X (D.coefficient c X) := (he X hX _).mp rfl
  exact hsave.tendsto hp hs hη

theorem coefficient_eq_leading (h : Calibrated ν Δ B z D) (hX : Admissible c X) :
    D.coefficient c X = leading ν Δ c (D.factor c) X :=
  (h.tendsto_ratio hX).limUnder_eq.symm

theorem coefficient_linear (h : Calibrated ν Δ B z D) (hX : Admissible c X)
    (hY : Admissible c Y) (a b : ℝ) :
    D.coefficient c (a • X + b • Y) = a * D.coefficient c X + b * D.coefficient c Y := by
  obtain ⟨_, _, H⟩ := h
  obtain ⟨_, _, _, _, _, _, hl, _⟩ := H c
  exact hl X Y hX hY a b

theorem coefficient_smul (h : Calibrated ν Δ B z D) (hX : Admissible c X) (a : ℝ) :
    D.coefficient c (a • X) = a * D.coefficient c X := by
  simpa only [zero_smul, add_zero, zero_mul] using h.coefficient_linear hX hX a 0

theorem coefficient_add (h : Calibrated ν Δ B z D) (hX : Admissible c X)
    (hY : Admissible c Y) :
    D.coefficient c (X + Y) = D.coefficient c X + D.coefficient c Y := by
  simpa only [one_smul, one_mul] using h.coefficient_linear hX hY 1 1

theorem coefficient_sub (h : Calibrated ν Δ B z D) (hX : Admissible c X)
    (hY : Admissible c Y) :
    D.coefficient c (X - Y) = D.coefficient c X - D.coefficient c Y := by
  simpa only [one_smul, one_mul, neg_one_smul, neg_one_mul, sub_eq_add_neg]
    using h.coefficient_linear hX hY 1 (-1)

theorem factor_eq_of_base (h : Calibrated ν Δ B z D) (h' : Calibrated ν Δ B z D')
    (hb : D.base c = D'.base c) : D.factor c =ᶠ[atTop] D'.factor c := by
  obtain ⟨_, _, H⟩ := h
  obtain ⟨_, _, H'⟩ := h'
  filter_upwards [(H c).2.1, (H' c).2.1] with n hn hn'
  rw [hn, hn', hb]

theorem coefficient_eq_of_base (h : Calibrated ν Δ B z D) (h' : Calibrated ν Δ B z D')
    (hb : D.base c = D'.base c) (hX : Admissible c X) :
    D.coefficient c X = D'.coefficient c X :=
  tendsto_nhds_unique_of_eventuallyEq (h.tendsto_ratio hX) (h'.tendsto_ratio hX)
    ((EventuallyEq.refl _ (antipodal ν Δ c X)).div (h.factor_eq_of_base h' hb))

end Calibrated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Ginibre
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Amplify

/-! Nonnegativity on the heated realization. The critical lattice
multiplier is kept on both legs and the temperature varies by row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Collision Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (CubicLabel)

namespace Infrared

variable {H A : Dipole} {G : ℝ → ℝ} {r s : ℝ}

theorem Dipole.Admissible.rotate (h : H.Admissible) (γ : Cubic) : (H.rotate γ).Admissible :=
  ⟨⟨CubicLabel.hasCompactSupport_orbitProbe γ h.1.1, fun _ => h.1.2 _⟩,
    ⟨CubicLabel.hasCompactSupport_orbitProbe γ h.2.1, fun _ => h.2.2 _⟩⟩

theorem Dipole.Admissible.scale (h : H.Admissible) (hr : 0 < r) : (H.scale r).Admissible :=
  ⟨window_resize h.1 hr, window_resize h.2 hr⟩

theorem law_covariance_nonneg {β : ℝ} {S : LatticeFamily} (hβ : 0 ≤ β)
    (hS : IsRawField S) (z : UnitFn) (a : Spacing) (hH : H.Admissible) (hA : A.Admissible)
    (hr : 0 < r) (hs : 0 < s) (hGr : 0 ≤ G r) (hGs : 0 ≤ G s) :
    0 ≤ covariance (law (XY.freeState β) S z a) G H A r s := by
  exact div_nonneg (Finset.sum_nonneg fun γ _ =>
    law_dipoleCov_nonneg hβ hS z a ((hH.rotate γ).scale hr) (hA.scale hs)) (by positivity)

end Infrared

open Infrared

/-- The exact centered covariance is nonnegative on a single heated
cluster law before uniqueness or any infrared limit. -/
theorem HeatedLimit.covariance_nonneg {ν : State} {S : LatticeFamily} {p : RealTest}
    {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
    (h : HeatedLimit ν S p T q u Q P) (hS : IsRawField S) (hT : Tendsto T atTop atTop)
    (hq : 0 < q) {H A : Dipole} (hH : H.Admissible) (hA : A.Admissible)
    {G : ℝ → ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hGr : 0 ≤ G r) (hGs : 0 ≤ G s) :
    0 ≤ Infrared.covariance P G H A r s := by
  apply ge_of_tendsto (tendsto_covariance h.heated G H A r s)
  filter_upwards [h.strict.tendsto_atTop.eventually
    (eventually_temperature_mem NonGaussian.Threshold.betaChi_pos hT hq)] with i hi
  exact law_covariance_nonneg hi.1.le hS _ _ hH hA hr hs hGr hGs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart.Mean

/-! A single regular ordinary radius supplies all units of the adaptive
bridge comparison. Small radii use the positive axial value at the
fixed threshold of the interior estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale

open NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (axial axial_pos boxDensity boxDensity_pos free_at_chi)
open Bridge.Chain.Adaptive (Record width_ratio density_ratio axial_density)
open Qualification (amplitude_pos)
open Critical (pointDecayConstant)
open Scaling.Thermal.Length (X)
local notation "ν" => XY.freeState betaChi

variable {p ρ C₀ : ℝ}

theorem axial_lower (hp : 1 ≤ p) (hC : 0 < C₀) :
    ∃ c > (0:ℝ), ∀ i : ℕ, Charge.Regular (X betaChi) p C₀ (2^i) →
      c * boxDensity ν (2^i) ≤ axial ν (2^i) := by
  obtain ⟨c,hc,h⟩ := Chart.magnetic free_at_chi hp hC 1
  refine ⟨c,hc,fun i hi => h _ (one_le_pow₀ one_le_two) hi (Pi.single 0 ((2^i:ℕ):ℤ)) ?_⟩
  rw [Critical.mem_box_norm,Pi.norm_single,Int.norm_natCast,one_mul]

theorem record (hp : 1 < p) (hp' : p < 2) (hρ : 4-p < ρ) (hr : ρ < 3) (hC : 0 < C₀) :
    ∃ A ≥ (1:ℝ), ∀ i, Charge.Regular (X betaChi) p C₀ (2^i) → Record ν ρ A i := by
  obtain ⟨F,hF,h⟩ := transfer hp hp' hρ hr hC
  obtain ⟨c,hc,hl⟩ := axial_lower hp.le hC
  let A := max F (max c⁻¹ pointDecayConstant)
  have h₁ : F ≤ A := le_max_left ..
  have h₂ : c⁻¹ ≤ A := (le_max_left ..).trans (le_max_right ..)
  have h₃ : pointDecayConstant ≤ A := (le_max_right ..).trans (le_max_right ..)
  refine ⟨A,hF.trans h₁,fun i hi => ⟨hF.trans h₁,fun j t ht => ?_,fun j t ht => ?_,fun j => ?_⟩⟩
  · refine (width_ratio (h i hi) (by omega : j ≤ i)).trans ?_
    rw [show (2:ℝ)^i/2^j = 2^t by rw [← ht,pow_add]; field_simp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity))
      (amplitude_pos free_at_chi _).le
  · have hd := (le_inv_mul_iff₀ hc).mpr (hl i hi)
    have he := hd.trans (mul_le_mul_of_nonneg_right h₂ (axial_pos free_at_chi _).le)
    refine (density_ratio free_at_chi (by omega : j ≤ i)).trans ?_
    rw [show (2:ℝ)^i/2^j = 2^t by rw [← ht,pow_add]; field_simp,mul_comm A,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  · exact (axial_density free_at_chi j).trans (mul_le_mul_of_nonneg_right h₃
      (boxDensity_pos free_at_chi (by positivity)).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale

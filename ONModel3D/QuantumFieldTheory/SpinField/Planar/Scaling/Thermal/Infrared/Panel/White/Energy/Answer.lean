module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Benefit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform coordinate and a sign whose mean is the selected magnetic reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Answer

open MeasureTheory
open Stress.Fixed.Gap.Report (Test)
open Equator.Window.Ramp.Budget.Trial
local notation "Ω" => SpinConfiguration 2

abbrev Bit := Fin 2 × Bool

def density (m : Ω → Fin 2 → ℝ) (θ : ℝ) (y : Bit) (σ : Ω) : ℝ :=
  (1 + Relay.sign y.2 * (θ * m σ y.1)) / 4

private theorem abs_sign (b : Bool) : |Relay.sign b| = 1 := by
  cases b <;> simp [Relay.sign]

theorem density_bounds {m : Ω → Fin 2 → ℝ} {θ : ℝ} {σ : Ω}
    (h : ∀ i, |θ * m σ i| ≤ 1) (y : Bit) :
    0 ≤ density m θ y σ ∧ density m θ y σ ≤ 1 / 2 := by
  have he : |Relay.sign y.2 * (θ * m σ y.1)| ≤ 1 := by
    rw [abs_mul, abs_sign, one_mul]
    exact h y.1
  unfold density
  constructor <;> linarith only [(abs_le.mp he).1, (abs_le.mp he).2]

theorem density_test {m : Ω → Fin 2 → ℝ} {θ : ℝ}
    (hm : ∀ i, Test (fun σ => θ * m σ i) 1) (y : Bit) :
    Test (density m θ y) (1 / 2) := by
  refine ⟨?_, fun σ => ?_⟩
  · exact (measurable_const.add (measurable_const.mul (hm y.1).1)).div_const _
  · have h := density_bounds (fun i => (hm i).2 σ) y
    exact (abs_of_nonneg h.1).trans_le h.2

theorem sum_density (m : Ω → Fin 2 → ℝ) (θ : ℝ) (σ : Ω) :
    ∑ y : Bit, density m θ y σ = 1 := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, density, Relay.sign]
  ring

/-- The upper cap gives a finite measure for all parameters. On a magnetic
channel with bounded coordinate means, the cap is inactive. -/
def weight (μ : Measure Ω) (m : Ω → Fin 2 → ℝ) (θ : ℝ) (y : Bit) : Measure Ω :=
  μ.withDensity (fun σ => ENNReal.ofReal (min (density m θ y σ) 1))

theorem weight_le (μ : Measure Ω) (m : Ω → Fin 2 → ℝ) (θ : ℝ) (y : Bit) :
    weight μ m θ y ≤ μ := by
  calc
    weight μ m θ y ≤ μ.withDensity 1 := by
      apply withDensity_mono
      exact ae_of_all _ fun σ => by
        change ENNReal.ofReal (min (density m θ y σ) 1) ≤ 1
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (min_le_right _ 1)
    _ = μ := withDensity_one

instance (μ : Measure Ω) [IsFiniteMeasure μ] (m : Ω → Fin 2 → ℝ) (θ : ℝ) (y : Bit) :
    IsFiniteMeasure (weight μ m θ y) :=
  isFiniteMeasure_of_le μ (weight_le μ m θ y)

theorem weight_eq (μ : Measure Ω) {m : Ω → Fin 2 → ℝ} {θ : ℝ}
    (hm : ∀ i, Test (fun σ => θ * m σ i) 1) (y : Bit) :
    weight μ m θ y = μ.withDensity (fun σ => ENNReal.ofReal (density m θ y σ)) := by
  unfold weight
  congr 1
  funext σ
  rw [min_eq_left ((density_bounds (fun i => (hm i).2 σ) y).2.trans (by norm_num))]

theorem integral_weight (μ : Measure Ω) {m : Ω → Fin 2 → ℝ} {θ : ℝ}
    (hm : ∀ i, Test (fun σ => θ * m σ i) 1) (y : Bit) (u : Ω → ℝ) :
    (∫ σ, u σ ∂weight μ m θ y) = ∫ σ, density m θ y σ * u σ ∂μ := by
  rw [weight_eq μ hm y, integral_withDensity_eq_integral_toReal_smul
    (density_test hm y).1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (density_bounds (fun i => (hm i).2 _) y).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Answer
end

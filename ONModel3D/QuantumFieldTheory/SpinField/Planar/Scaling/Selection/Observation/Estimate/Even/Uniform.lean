module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even.Uniform.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Pairing
import Mathlib.Tactic.Positivity

/-! A uniform bound for the distant contribution to the discrete moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even

open Critical
open Speed (spacing)
open Equator.Peak.Wall (terminal)
open Discrete.Cover (offsets offset_bounds)

variable {t K : ℝ} {m M l : ℕ} {d : ℤ} {z x : Site} {a : Spacing}

open MeasureTheory Stress.Fixed
open NonGaussian (betaChi)
open Thermal.Dose.Transport (magnet magnet_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Original lattice moment on any occupied outer shell. The
prediction radius is the integer terminal radius at the shell time
with a fixed shift of the logarithmic scale. -/
theorem uniform (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε C D : ℝ, 0 < ε ∧ 0 < C ∧ 0 < D ∧
      ∀ {n h m M : ℕ} {d : ℤ} {t K : ℝ} {z : Site} {X : Observable}
        (k : Fin n → Fin 2) (x : Fin n → Site) (j : Fin n),
      let a := spacing t
      let r := terminal (t + d + Real.log (1/1000))
      a.val ≤ 1 → 1 ≤ K → 1 ≤ h → 16*h ≤ ⌈K/a.val⌉₊ →
      (∀ i, a.val * ‖x i‖ ≤ K/4) →
      (∀ i j, i ≠ j → 8*(h:ℝ) ≤ ‖x i - x j‖) →
      10000*K ≤ Real.exp d → z ∈ offsets a m M d →
      IsScalarProbe X → DependsOn X (box r : Set Site) →
      (∫ σ, X σ ∂ν.toMeasure) = 0 →
      |Discrete.moment ν k x X (x j + z)| ≤
        C * (K / Real.exp d)^(1+ε) * prediction X r * (D * magnet ν h)^n := by
  obtain ⟨ε,C,D,hε,hC,hD,H⟩ := far_word hν
  refine ⟨ε,C * (4000:ℝ)^(1+ε),D,hε,by positivity,hD,?_⟩
  intro n h m M d t K z X k x j a r ha hk hh hl hx hs hd hz hX hR h₀
  obtain ⟨hr,hu⟩ := Uniform.comparison ha hk hd
  have h₁ := Uniform.distant ha hk (hx j) hd hz
  refine (H k x hh hl hr h₁ hX hR h₀ (fun i => Uniform.inside (hx i)) hs).trans ?_
  have hb := Real.rpow_le_rpow (by positivity) hu (by positivity : 0 ≤ 1+ε)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hb
  rw [mul_assoc C ((4000:ℝ)^(1+ε))]
  have hm := magnet_pos hν hh
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb hC.le) (prediction_nonneg X r)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even

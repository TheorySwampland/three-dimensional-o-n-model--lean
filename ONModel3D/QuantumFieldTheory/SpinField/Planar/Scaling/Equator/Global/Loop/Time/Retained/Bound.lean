module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Driver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Replace the retained signal by a finite straight secant without
losing the sign of its subsequent comparison with the strip term.
Only the coefficient of the signal is changed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Probe.Straight Window.Pulse
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α t p A : ℝ}
variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

open Solo (mask signal)

private theorem account {P Z F K d : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hp : 1/2*Z ≤ P) (hf : F ≤ P + K*d*(1+Z)) :
    F ≤ (1+2*K*d)*P + 2*K*d := by
  have hh := mul_le_mul_of_nonneg_left hp (mul_nonneg hK hd)
  linarith only [hf,hh,mul_nonneg hK hd]

theorem bound (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (ha' : α < 1/64) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ Ioc (0:ℝ) (1/384), ∀ ε ∈ Ioc (0:ℝ) 1, ∀ C₀ ≥ (0:ℝ),
      C₀ * (p + ε^(1/12:ℝ)) ≤ 1/2 → ∀ v ∈ Ioc (0:ℝ) 1, ∀ t : ℝ,
        smooth α (arm (entropy ν) v) t ≤
          (1+C*(ε^(3/200:ℝ)/v))*smooth α (signal (entropy ν) (mask C₀ p ε)) t +
            C*(ε^(3/200:ℝ)/v) := by
  obtain ⟨Q,h⟩ := rule hν ha ha'
  have hQ := (price_pos Q).le
  refine ⟨2*price Q,by positivity,fun p hp ε he C₀ hC hc v hv t => ?_⟩
  have hm := Solo.mask_lower hν ha hC hp.1 he hc t
  refine account hQ (div_nonneg (rpow_nonneg he.1.le _) hv.1.le) hm ?_
  have hs := Compare.soft hν ha hp he hC hc hv.1 (h.positive he) t
  rw [add_assoc] at hs
  exact hs.trans (add_le_add le_rfl (payment hν ha h hp he hv t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

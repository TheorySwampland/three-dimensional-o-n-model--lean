module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Mean
import Mathlib.Tactic.Linarith

/-! Recover the actual angular reading from two interior means. The
two work integrals keep their true angular labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed

open Filter MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x b t u : ℝ}

theorem twice (hb : b ∈ Icc (exp x/32) (exp x/16)) :
    b ∈ Icc (exp x/32) (exp x/8) ∧ 2*b ∈ Icc (exp x/32) (exp x/8) := by
  have hl := exp_pos x
  exact ⟨⟨hb.1,by linarith only [hl,hb.2]⟩,
    ⟨by linarith only [hl,hb.1],by linarith only [hb.2]⟩⟩

private theorem enclose {A B U H Y W : ℝ} (hl : A ≤ U) (hu : U ≤ 2*B-A)
    (ha : |A-H| ≤ Y) (hb : |B-H| ≤ W) (hw : 0 ≤ W) :
    |U-H| ≤ Y + 2*W :=
  abs_le.mpr ⟨by linarith only [hl,(abs_le.mp ha).1,hw],
    by linarith only [hu,(abs_le.mp ha).1,(abs_le.mp hb).2]⟩

theorem endpoint (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (hb : b ∈ Icc (exp x/32) (exp x/16)) (htu : t ≤ u) :
    |Radial.endpoint (entropy ν) b t u - profile (entropy ν) p (t,x)| ≤
      3 * price p * budget (entropy ν) p x t +
      3 * price p * (∫ s in t..u, budget (entropy ν) p x s) +
      price p * ∫ s in t..u, (2 * work (entropy ν) (2*b) s + work (entropy ν) b s) := by
  have hs := Radial.sector (Plane.strip hν) (force_data hν).2.1
  obtain ⟨h₁,h₂⟩ := twice hb
  have hy := budget_integrable hν hp.1 hx t u
  have hi := price_integrable hν (valid hx h₁) t u
  have hj := price_integrable hν (valid hx h₂) t u
  have ha := mean hν hp hx h₁ htu
  have hc := mean hν hp hx h₂ htu
  have h := enclose (hs.lower (valid hx h₁) t u)
    (hs.upper (valid hx h₁).1 (valid hx h₂).2 t u) ha hc ((abs_nonneg _).trans hc)
  rw [intervalIntegral.integral_add hy hi,intervalIntegral.integral_add hy hj] at h
  rw [intervalIntegral.integral_add (hj.const_mul 2) hi,intervalIntegral.integral_const_mul]
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed
end

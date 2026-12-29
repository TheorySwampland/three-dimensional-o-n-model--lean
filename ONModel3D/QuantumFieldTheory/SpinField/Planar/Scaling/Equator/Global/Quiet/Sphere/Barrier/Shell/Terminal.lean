module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Shell.Step
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The terminal second moment of a transverse reading is bounded by
the original zero-field pair function, even with a hole in the box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Shell

open NonGaussian MeasureTheory
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Pressure
open Critical.Cut (box_subset)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K k : ℝ}
    {R n : ℕ} {Ω D H : Finset Site} {a b c w v : Site → ℝ}
    {o : ↥Ω} {F G W A E : Reading ↥Ω}

theorem cauchy (hW : Ferro W) (hF : Continuous F) (hG : Continuous G) :
    Twist.average W (F*G)^2 ≤ Twist.average W (F*F) * Twist.average W (G*G) := by
  have hi {L : Reading ↥Ω} (hl : Continuous L) :
      Integrable (fun z => L z * W z) (XY.product ↥Ω) :=
    (hl.fun_mul hW.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h (t : ℝ) : 0 ≤ Twist.average W (F*F) * (t*t) +
      (2*Twist.average W (F*G)) * t + Twist.average W (G*G) := by
    have hr := hi (hF.mul hF)
    have hs := hi (hF.mul hG)
    have hu := hi (hG.mul hG)
    have hv : Integrable (fun z => (F*F) z * W z * (t*t) + 2*((F*G) z * W z)*t)
        (XY.product ↥Ω) := (hr.mul_const (t*t)).add ((hs.const_mul 2).mul_const t)
    rw [Twist.average,Twist.average,Twist.average,div_mul_eq_mul_div,← mul_div_assoc,
      div_mul_eq_mul_div,← add_div,← add_div]
    apply div_nonneg _ hW.mass_pos.le
    rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add (hr.mul_const _) ((hs.const_mul _).mul_const _)]
    rw [← integral_add hv hu]
    apply integral_nonneg
    intro z
    simp only [Pi.mul_apply,Pi.zero_apply]
    nlinarith only [mul_nonneg (sq_nonneg (F z*t+G z)) (hW.pos z).le]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

theorem terminal {g : ↥Ω → ℝ} (o : ↥Ω) (hD : D ⊆ Ω) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hF : Continuous F) :
    Twist.average (weight o D a) (F * Spin.probe g)^2 ≤
      Twist.average (weight o D a) (F*F) * Probe.Box.pair 0 g g :=
  (cauchy (ferro o D ha) hF (Spin.continuous_probe g)).trans (mul_le_mul_of_nonneg_left
    (Spin.square o hD ha hg) (Angle.square_nonneg (ferro o D ha) _))

theorem zero_nonneg (o : ↥Ω) (g : ↥Ω → ℝ) : 0 ≤ Probe.Box.pair 0 g g := by
  rw [show Probe.Box.pair 0 g g = _ from Spin.pair o 0 g g]
  exact Angle.square_nonneg (ferro o Ω (le_refl 0)) _

theorem ferro_one (Ω : Finset Site) : Ferro (1 : Reading ↥Ω) := by
  have he : field (Ω := Ω) 0 = (1 : Reading ↥Ω) := by
    funext z
    simp [Pressure.field]
  exact he ▸ field_ferro (Ω := Ω) (w := 0) (fun _ => le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Shell

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Column
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Triangle.Result

/-! The triangle bounds on the two ends of the directed kernel in
ratio/arm.md (3)–(4). The small-signal case compares the terminal
axial ratio with the initial ratio in box units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window

open MeasureTheory StatisticalMechanics
open Bridge (background)
open Bridge.Arm (IsVisit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}
  {u v : ℕ} {x y z : Site} {d : ℝ}

private theorem triangle (hν : IsFreeBoundaryState betaChi ν)
    (hp : IsVisit betaChi P) (y z : Site) :
    P z - twoPoint ν z * P y / twoPoint ν y ≤ background ν y 0 z ∧
      background ν y 0 z ≤ P z + twoPoint ν z * P y / twoPoint ν y := by
  rw [free_unique hν free_at_chi]
  have h := hp.triangle y z
  exact ⟨(le_abs_self _).trans h.1,h.2⟩

private theorem factor_le (hν : IsFreeBoundaryState betaChi ν)
    (hp : IsVisit betaChi P) (hd : 0 < d)
    (hy : d * axial ν v ≤ twoPoint ν y) (hpy : P y ≤ P (Pi.single 0 (v : ℤ))) :
    P y / twoPoint ν y ≤ axialRatio ν P v / d := by
  rw [axialRatio,div_div,mul_comm (axial ν v)]
  exact div_le_div₀ (hp.pos _).le hpy (mul_pos hd (axial_pos hν _)) hy

theorem signal_lower (hν : IsFreeBoundaryState betaChi ν) (hp : IsVisit betaChi P)
    (hu : 0 < u) (hd : 0 < d)
    (hy : d * axial ν v ≤ twoPoint ν y) (hpy : P y ≤ P (Pi.single 0 (v : ℤ)))
    (hz : (u : ℝ) / 8 ≤ ‖z‖) (hpz : P (Pi.single 0 (u : ℤ)) ≤ P z)
    (hsmall : axialRatio ν P v ≤ d / (2 * pointFactor) * visitRatio ν P u) :
    P (Pi.single 0 (u : ℤ)) / 2 ≤ background ν y 0 z := by
  have hU := boxDensity_pos hν hu
  have hC := pointFactor_pos
  have hl := factor_le hν hp hd hy hpy
  have h : twoPoint ν z * P y / twoPoint ν y ≤ P (Pi.single 0 (u : ℤ)) / 2 := by
    rw [mul_div_assoc]
    calc
      _ ≤ (pointFactor * boxDensity ν u) *
          (d / (2 * pointFactor) * visitRatio ν P u / d) :=
        mul_le_mul (shell_point hν hu hz) (hl.trans (div_le_div_of_nonneg_right hsmall hd.le))
          (div_nonneg (hp.pos _).le (twoPoint_nonneg hν _)) (by positivity)
      _ = _ := by unfold visitRatio; field_simp
  exact le_trans (by linarith only [hpz,h]) (triangle hν hp y z).1

theorem signal_upper (hν : IsFreeBoundaryState betaChi ν) (hp : IsVisit betaChi P)
    (hd : 0 < d) (hy : d * axial ν v ≤ twoPoint ν y)
    (hpy : P y ≤ P (Pi.single 0 (v : ℤ))) (hx : (v : ℝ) ≤ ‖x‖)
    (hpx : P x ≤ P (Pi.single 0 (v : ℤ))) :
    background ν y 0 x ≤ (1 + 1/d) * P (Pi.single 0 (v : ℤ)) := by
  have hV := axial_pos hν v
  refine (triangle hν hp y x).2.trans ?_
  rw [mul_div_assoc]
  calc
    _ ≤ P (Pi.single 0 (v : ℤ)) + axial ν v * (axialRatio ν P v / d) :=
      add_le_add hpx (mul_le_mul (twoPoint_le_axial_of_norm hν hx) (factor_le hν hp hd hy hpy)
        (div_nonneg (hp.pos _).le (twoPoint_nonneg hν _)) hV.le)
    _ = _ := by unfold axialRatio; field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window

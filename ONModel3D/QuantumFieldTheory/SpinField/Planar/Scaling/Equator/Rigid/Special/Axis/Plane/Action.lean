module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Action
import Mathlib.Tactic.Ring

/-! The frequency phase and the isometric dilation act on every
interior exponential with their exact scalar weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane

open Filter MeasureTheory Complex Spectral
open scoped Topology

variable {q a : ℝ} {z : ℂ}

theorem phase_wave (hq : 0 < q) (hz : 0 < z.re) (b : ℝ) :
    phase q b (wave q z) = wave q (z-I*b) := by
  have hw : 0 < (z-I*b).re := by simpa using hz
  apply Lp.ext
  filter_upwards [phase_apply q b (wave q z),wave_value hq hz,wave_value hq hw]
    with x hx hy ht
  rw [hx,hy,ht,point,point,← exp_add]
  congr 1
  ring

theorem dilation_wave (hq : 0 < q) (hz : 0 < z.re) (ha : 0 < a) :
    dilation q a ha (wave q z) = (↑(a^(q/2)) : ℂ) • wave q (a*z) := by
  have hw : 0 < ((a:ℂ)*z).re := by simpa using mul_pos ha hz
  have ht : QuasiMeasurePreserving (fun x => a*x) (weight q) (weight q) :=
    ⟨by fun_prop,by rw [Spectral.scale q ha]; exact Measure.smul_absolutelyContinuous⟩
  apply Lp.ext
  filter_upwards [dilation_apply q a ha (wave q z),ht.ae_eq_comp (wave_value hq hz),
    wave_value hq hw,Lp.coeFn_smul (↑(a^(q/2)) : ℂ) (wave q (a*z))]
    with x hx hy hz' hu
  simp only [Function.comp_apply] at hy
  rw [hx,hy,hu,Pi.smul_apply,hz',Complex.coe_smul,point,point,ofReal_mul]
  congr 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane

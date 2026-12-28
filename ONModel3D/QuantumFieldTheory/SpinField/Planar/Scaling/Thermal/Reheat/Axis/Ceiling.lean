module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Reading

/-! The derivative ceiling of two in the log density follows from
mass-shell positivity throughout the heated family. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory
open Equator.Rigid (axialSpectrum shell Spectrum shell_contraction)

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ} {w : ℝ → ℝ}

theorem upper (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hP : P ∈ family S) (hw : Spectrum (axialSpectrum P) w)
    (hd : Differentiable ℝ (logDensity w P)) (s : ℝ) : deriv (logDensity w P) s ≤ 2 := by
  obtain ⟨m,hm,he⟩ := shells hS hg hη hc hC hP
  have := hm.locallyFinite
  have ha : Antitone (fun t => logDensity w P t - 2*t) := by
    intro a b hab
    unfold logDensity
    rw [he] at hw ⊢
    have hh := Real.log_le_log (mul_pos (Real.exp_pos _) (hw.square_pos b))
      (shell_contraction hm.nonneg hw hab)
    rw [Real.log_mul (Real.exp_pos _).ne' (hw.square_pos _).ne',Real.log_exp] at hh
    unfold Equator.Rigid.profile
    linarith only [hh]
  have hh := ha.deriv_nonpos (x := s)
  have hu := ((hd s).hasDerivAt.sub ((hasDerivAt_id' s).const_mul 2)).deriv
  change deriv (logDensity w P - fun y => 2*y) s ≤ 0 at hh
  rw [hu,mul_one] at hh
  exact sub_nonpos.mp hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

module

public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Scale

/-! The ratio of the three leading heat traces is the mass of the mixed Gaussian kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture

open MeasureTheory Filter Real
open Shape (coefficient theta d B widths)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N L : ℕ+} {r R M : ℕ} {ρ β A : ℝ}

theorem middle_pos (hr : 0 < r) (hM : r+R = 2*M) : 0 < M := by omega

theorem log_coefficient (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) :
    log (coefficient N ρ r) =
      -log (Shape.cN N) + d N * (log ρ - log r) + d N * B r := by
  have hp := Shape.cN_pos N
  rw [coefficient, log_mul (by positivity) (exp_pos _).ne',
    log_mul (by positivity) (by positivity), log_div one_ne_zero hp.ne',
    log_one, zero_sub, log_rpow (by positivity), log_div hρ.ne' (by positivity), log_exp]

theorem log_mass (N : ℕ+) (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) :
    log (ZeroMode.mass N r R) =
      d N * ((log r + log R) / 2 - log M) := by
  have hm := middle_pos hr hM
  have he : (r:ℝ) + R = 2*M := by exact_mod_cast hM
  rw [ZeroMode.mass, log_rpow (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_sqrt (by positivity),
    log_mul (by positivity) (by positivity), he, log_mul (by positivity) (by positivity)]
  ring

theorem coefficient_ratio (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) :
    coefficient N ρ M / (√(coefficient N ρ r) * √(coefficient N ρ R)) =
      ZeroMode.mass N r R * exp (d N * (B M - (B r + B R) / 2)) := by
  have hm := middle_pos hr hM
  have hp := Shape.coefficient_pos N hρ hr
  have hq := Shape.coefficient_pos N hρ hR
  have ht := Shape.coefficient_pos N hρ hm
  have hz := ZeroMode.mass_pos N hr hR
  apply (Real.log_injOn_pos (show 0 < _ by positivity) (show 0 < _ by positivity))
  rw [log_div ht.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_sqrt hp.le, log_sqrt hq.le, log_coefficient N hρ hr,
    log_coefficient N hρ hR, log_coefficient N hρ hm,
    log_mul hz.ne' (exp_pos _).ne', log_mass N hr hR hM, log_exp]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture
end

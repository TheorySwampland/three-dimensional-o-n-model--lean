module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Exponential

/-! A single analytic table handles unbounded logarithms of chart scales. Its exponential reserve is paid by the fixed position weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface

open Network Network.Flow Filter Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (series measurable_coefficient)
open Residue (Expands)
open Real (exp log)
open scoped Classical Topology

variable {t r : ℝ} {Δ : ℝ → ℝ}

namespace Kelvin

def term (r : ℝ) (j : ℕ) :=
  Scaling.Selection.Letter.Period.Magnetic.Initial.coefficient
    (fun x : ℝ => exp (-(r*|x|))) id j

theorem term_bound (hr : 0 < r) (j : ℕ) (x : ℝ) :
    ‖term r j x‖ ≤ (r⁻¹)^j := by
  rw [term,Scaling.Selection.Letter.Period.Magnetic.Initial.coefficient,id_eq,
    mul_div_assoc,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),abs_div,abs_pow,
    Nat.abs_cast,Real.exp_neg,← div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _),inv_pow,
    ← div_eq_inv_mul,le_div_iff₀ (pow_pos hr _),div_mul_eq_mul_div,mul_comm _ (r^j),← mul_pow]
  exact Real.pow_div_factorial_le_exp _ (mul_nonneg hr.le (abs_nonneg x)) j

def basis (hr : 0 < r) (j : ℕ) : Table.Map ℝ :=
  Table.ofBound (term r j)
    (measurable_coefficient ((measurable_const.mul measurable_id.abs).neg.exp) measurable_id j)
    _ (term_bound hr j)

theorem basis_bound (hr : 0 < r) (j : ℕ) : ‖basis hr j‖ ≤ (r⁻¹)^j :=
  (Table.norm_le (pow_nonneg (inv_pos.mpr hr).le j)).mpr (term_bound hr j)

def sum (hr : 0 < r) (z : ℝ) : Table.Map ℝ := ∑' j, z^j • basis hr j

theorem terms (hr : 0 < r) {z : ℝ} (hz : ‖z‖ < r) :
    HasSum (fun j => z^j • basis hr j) (sum hr z) := by
  have h : ‖z‖ * r⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one hr]
    exact hz
  refine (Summable.of_norm_bounded
    (summable_geometric_of_lt_one (mul_nonneg (norm_nonneg _) (inv_pos.mpr hr).le) h)
      fun j => ?_).hasSum
  rw [norm_smul,norm_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (basis_bound hr j) (pow_nonneg (norm_nonneg _) _)

theorem analytic (hr : 0 < r) : AnalyticAt ℝ (sum hr) 0 := by
  let p : FormalMultilinearSeries ℝ ℝ (Table.Map ℝ) :=
    fun j => ContinuousMultilinearMap.mkPiRing ℝ (Fin j) (basis hr j)
  have hp (j : ℕ) : p.coeff j = basis hr j := by
    simp [p,FormalMultilinearSeries.coeff]
  refine ⟨p,hasFPowerSeriesAt_iff.mpr ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with z hz
  simpa only [zero_add,hp] using terms hr (show ‖z‖ < r by simpa using hz)

theorem sum_value (hr : 0 < r) {z : ℝ} (hz : ‖z‖ < r) (x : ℝ) :
    sum hr z x = exp (-(r*|x|)) * exp (z*x) := by
  refine ((Table.eval x).hasSum (terms hr hz)).unique ?_
  exact (Scaling.Selection.Letter.Period.Magnetic.Initial.series
    (fun y : ℝ => exp (-(r*|y|))) id x z).congr_fun fun _ => rfl

end Kelvin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end

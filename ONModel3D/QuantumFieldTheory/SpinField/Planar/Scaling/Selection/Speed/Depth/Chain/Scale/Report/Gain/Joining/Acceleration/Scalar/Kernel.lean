module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Map
import Mathlib.Tactic.Ring

/-! A rotated real part realizes the modulus of any one
test. Thus the high-sector estimate holds without paying a
separate cost for the imaginary coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem norm_le_real {M : ℝ} (hM : 0 ≤ M) (z : Hull E)
    (h : ∀ c : ℂ, ‖real E (c • z)‖ ≤ ‖c‖*M) : ‖z‖ ≤ M := by
  refine z.val.opNorm_le_bound hM fun f => ?_
  let w := z.val f
  by_cases hw : w = 0
  · change ‖w‖ ≤ _
    rw [hw,norm_zero]
    exact mul_nonneg hM (norm_nonneg _)
  let c := conj w
  have hc : ‖c‖ = ‖w‖ := Complex.norm_conj _
  have he : f (real E (c • z)) = ‖w‖^2 := by
    rw [read_real]
    change (conj w * w).re = _
    rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  refine (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hw)).mp ?_
  change ‖w‖ * ‖w‖ ≤ ‖w‖ * (M * ‖f‖)
  rw [← sq,← he]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (f.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (h c) (norm_nonneg _)).trans_eq
    (by rw [hc]; ring))

theorem kernel {M : ℝ} (hM : 0 ≤ M) (Q : E →L[ℝ] F) (A : E →L[ℝ] G)
    (h : ∀ x, Q x = 0 → ‖A x‖ ≤ M * ‖x‖) (z : Hull E) (hz : extend Q z = 0) :
    ‖extend A z‖ ≤ M * ‖z‖ := by
  refine norm_le_real (mul_nonneg hM (norm_nonneg _)) _ fun c => ?_
  rw [← map_smul,extend_real]
  have he : Q (real E (c • z)) = 0 := by
    rw [← extend_real,map_smul,hz,smul_zero,map_zero]
  exact (h _ he).trans ((mul_le_mul_of_nonneg_left (real_norm _) hM).trans_eq
    (by rw [norm_smul,mul_left_comm]))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end

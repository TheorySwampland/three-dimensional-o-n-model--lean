module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Gate.Expression
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Tube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the base point the normalized denominator lies in a
fixed compact subinterval of the positive reals. Hence clipping
the numerator preserves the germ of the gate there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate

open Filter Real Motion
open QFTInfra.Foundation (Point)
open scoped Topology

theorem polynomial_zero (a : Coefficient) : polynomial a 0 = 1 := by
  simp [polynomial,quadratic_dot]

theorem at_zero (d : Fixed) (a z : Point 2) (K : ℝ) :
    denom (d,parameters a z K) 0 =
      ((depth (a+z))⁻¹)^2 * (1+quadratic (a+z)) := by
  simp only [denom,displacement,polynomial_zero,smul_zero,add_zero,one_smul,sub_self,
    zero_smul,parameters,quadratic_smul,one_mul]
  ring

theorem denom_bounds (d : Fixed) (a z : Point 2) (K : ℝ) :
    1/16 < denom (d,parameters a z K) 0 ∧ denom (d,parameters a z K) 0 < 3/2 := by
  rw [at_zero,inv_pow]
  have h := pow_pos (depth_pos (a+z)) 2
  rw [lt_inv_mul_iff₀ h,inv_mul_lt_iff₀ h]
  unfold depth
  constructor
  · linarith only [sq_nonneg (‖a+z‖-1),sq_nonneg ‖a+z‖,Lattice.quadratic_lower (a+z)]
  linarith only [quadratic_norm (a+z),norm_nonneg (a+z),sq_nonneg ‖a+z‖]

set_option maxHeartbeats 600000 in
theorem clipping (d : Fixed) (a z : Point 2) (K : ℝ) :
    model (d,parameters a z K) =ᶠ[𝓝 0] fun v =>
      smoothTransition (K*((depth (a+z))⁻¹)^2 * polynomial d.2.1 v /
        denom (d,parameters a z K) v - 1) := by
  have hd : Continuous (denom (d,parameters a z K)) :=
    smooth_denom.continuous.uncurry_left _
  have he : Continuous (polynomial d.2.1) := by
    change Continuous (fun v => polynomial d.2.1 v)
    simp only [polynomial,quadratic_dot,dotProduct]
    fun_prop
  obtain ⟨hl,hu⟩ := denom_bounds d a z K
  have hp : 3/4 < polynomial d.2.1 0 := by rw [polynomial_zero]; norm_num
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hl),
    hd.continuousAt.eventually (gt_mem_nhds hu),he.continuousAt.eventually (lt_mem_nhds hp)]
    with v hv hq hw
  rw [model,safe_eq hv.le]
  change smoothTransition (min 4 (K*((depth (a+z))⁻¹)^2) * polynomial d.2.1 v / _ - 1) = _
  rcases le_total (K*((depth (a+z))⁻¹)^2) 4 with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h]
  have hh {b : ℝ} (hb : 4 ≤ b) :
      smoothTransition (b * polynomial d.2.1 v / denom (d,parameters a z K) v - 1) = 1 := by
    apply smoothTransition.one_of_one_le
    rw [le_sub_iff_add_le,le_div_iff₀ (lt_trans (by norm_num) hv)]
    linarith only [hq,mul_le_mul hb hw.le (by norm_num) (by linarith only [hb])]
  rw [hh le_rfl,hh h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate
end

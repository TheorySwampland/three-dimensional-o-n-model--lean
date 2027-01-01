module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Map
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! Use the same scalar and graph normalization over real and complex
inputs. The corresponding products can then be compared on real
arguments via the canonical embedding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

open Acceleration.Scalar (Hull embed extend extend_norm extend_embed embed_norm)

variable {b p k c D : ℝ} {n : ℕ}

def unit (c : ℝ) (u : E) := embed E (c⁻¹ • u)

theorem unit_norm (hc : 1 ≤ c) {u : E} (hu : ‖u‖ ≤ c) : ‖unit c u‖ ≤ 1 := by
  have hp := zero_lt_one.trans_le hc
  rw [unit,embed_norm,norm_smul_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_one]
  exact hu

def read (b p k c : ℝ) (n : ℕ) (T : G →L[ℝ] E) : Hull G →L[ℂ] Hull E :=
  extend (scale b p k n (c⁻¹ • T))

theorem read_cost (hb : 1 ≤ b) (hp : 0 ≤ p) (hk : 0 ≤ k) (hc : 1 ≤ c)
    (n : ℕ) {T : G →L[ℝ] E} (ht : ‖T‖ ≤ D) :
    ‖read b p k c n T‖ * exp (2*(k*n)) ≤ D := by
  have hc' := zero_lt_one.trans_le hc
  refine (mul_le_mul_of_nonneg_right (extend_norm _) (exp_pos _).le).trans
    (scale_bound hb hp hk (by norm_num) n ?_)
  refine (norm_smul_le c⁻¹ T).trans ?_
  rw [Real.norm_of_nonneg (inv_pos.mpr hc').le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hc)).trans ht

theorem read_real (T : G →L[ℝ] E) (x : G) :
    read b p k c n T (embed G x) = embed E (c⁻¹ • scale b p k n T x) := by
  rw [read,extend_embed,scale,scale,_root_.smul_apply,_root_.smul_apply,_root_.smul_apply,
    smul_comm]

theorem center (T : G →L[ℝ] E) (u : E) (a : G →L[ℝ] ℝ) (x : G) :
    read b p k c n T (embed G x) - (scale b p k n a x : ℂ) • unit c u =
      embed E (c⁻¹ • scale b p k n (T - a.smulRight u) x) := by
  rw [read_real,unit,Complex.coe_smul,← map_smul (embed E),← map_sub]
  refine congrArg (embed E) ?_
  simp only [scale,_root_.smul_apply,_root_.sub_apply,ContinuousLinearMap.smulRight_apply,
    smul_sub,smul_eq_mul]
  module

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

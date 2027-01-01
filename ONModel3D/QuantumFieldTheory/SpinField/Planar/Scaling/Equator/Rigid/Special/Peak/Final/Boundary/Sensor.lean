module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Active
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! With a fixed positive sensor radius, the transported
direction is bounded and Lipschitz. Both constants grow by
at most the fourth power of the reciprocal radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Boundary

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

variable {E B J K D₀ E₀ M n : ℝ} {L a : Point 2 → ℝ} {p : Band.Chart}

def cost (K E h : ℝ) := K*E*h⁻¹^4

namespace Active

variable (g : Active p E h x)
include g

theorem compact (hz : Source.Lattice.direction p.t p.s h x p.u y ≠ 0) : ‖y‖ ≤ 2*E := by
  rw [g.sensor] at hz
  have hr := mul_pos g.width.1 (breadth_pos p.t p.pos x p.path.1)
  have he := (lt_of_not_ge fun hi => (right_ne_zero_of_mul hz) (localKernel_large _ hi)).le
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,
    norm_sub_rev] at he
  have hb := mul_le_mul g.width.2 g.units.1 (breadth_pos p.t p.pos x p.path.1).le
    (by norm_num)
  linarith only [he,hb,norm_le_norm_add_norm_sub (moving p.t p.s x p.u) y,g.center,g.price.one]

theorem cost_ge (hk : 1 ≤ K) : 1 ≤ cost K E h := by
  have he : 1 ≤ h⁻¹ := one_le_inv₀ g.width.1 |>.mpr (by linarith only [g.width.2])
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk g.price.one)
    (one_le_pow₀ he)

theorem test (hk : 1 ≤ K) (hc : Controlled K) :
    Single.Test (cost K E h) (Source.Lattice.direction p.t p.s h x p.u) := by
  have hd := hc _ ((skew_bound (atPoint p.s x) p.path g.width.1.le).trans g.width.2)
  have hv := breadth_pos p.t p.pos x p.path.1
  have hi := g.width.1
  have hp := zero_lt_one.trans_le hk
  refine ⟨(direction_smooth p.t p.s x p.u hi g.pole).continuous,?_,?_⟩
  · intro y
    rw [g.sensor,abs_mul,abs_of_pos (by positivity : 0 < h⁻¹^3)]
    refine (mul_le_mul_of_nonneg_left (hd.2.1 _) (by positivity : 0 ≤ h⁻¹^3)).trans ?_
    have he : 1 ≤ h⁻¹ := (one_le_inv₀ hi).mpr (by linarith only [g.width.2])
    rw [mul_comm]
    exact mul_le_mul (le_mul_of_one_le_right hp.le g.price.one)
      (pow_le_pow_right₀ he (by decide)) (by positivity) (by have := g.price.one; positivity)
  intro y z
  rw [g.sensor,g.sensor,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < h⁻¹^3)]
  refine (mul_le_mul_of_nonneg_left (hd.2.2 _ _) (by positivity : 0 ≤ h⁻¹^3)).trans ?_
  rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg
    (inv_pos.mpr (mul_pos hi hv)).le,mul_inv]
  have he := mul_le_mul_of_nonneg_right g.units.2
    (show 0 ≤ K*h⁻¹^4*‖y-z‖ by positivity)
  unfold cost
  linarith only [he]

end Active

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Upper
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first chart change may enlarge the horizon, at a fixed
cost per occurrence. Separate its contribution from the surviving
gap integral and the exact mark price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Pocket (itemCost charge enough horizon)
open Spherical.Atlas.Gap (outerCost)
open Real (exp log)

variable {κ : Type} {F : Frame κ} {K C H N a P δ ε R : ℝ}

theorem initial_expanded (F : Frame κ) (K C H N a P δ ε Y : ℝ) (n j : ℕ) :
    ((1+2/ε)^n * exp (ε*j)) *
      (enough F K N C H P a δ^n * a^j *
        exp (charge K δ * (Y+n*outerCost*log (stretch F K)))) =
    itemCost F K N C H P a δ ε (stretch F K)^n * a^j *
      exp (ε*j+charge K δ*Y) := by
  unfold itemCost
  rw [mul_pow (_*_) (exp _) n,mul_pow (_+_) (enough F K N C H P a δ) n,
    ← Real.exp_natCast_mul,show charge K δ * (Y+n*outerCost*log (stretch F K)) =
    (n:ℝ)*(charge K δ*outerCost*log (stretch F K)) + charge K δ*Y by ring,
    Real.exp_add,Real.exp_add]
  ring

theorem initial_paid [Fintype κ] {b : Book κ} {L : Space ℝ →ₗ[ℝ] ℝ}
    {D : Module.End ℝ (κ → ℝ)} {w : Atlas.Space}
    (hc : Mixed.Pocket.Cost b L D F (AddMonoidHom.id ℝ) w K C H N a P δ)
    (hε : 0 < ε) (g : Graph) (hR : 0 < R) :
    initial F K C H N a P δ ε R g ≤
      itemCost F K N C H P a δ ε (stretch F K)^g.word.1 * a^count g.word.2 *
        exp (ε*count g.word.2+charge K δ*g.gap R) := by
  have hu := zero_lt_one.trans_le (hc.rate.large.trans hc.base)
  have ha := hc.rate.positive
  rw [← initial_expanded]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (horizon g hR (stretch_one F hc.width_pos)) hc.nonneg)) (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Expense
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert one face of the double reading to the price of
the original registered graph. The small reserve is independent
of the number of occurrences and of their layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Pocket (charge itemCost)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Real (exp log)

variable {κ : Type} {F : Frame κ} {K ζ R r : ℝ} {η : Wide} {c : Point 2}
    {M m : Model F} {U H N P : ℝ}

theorem powers {X Z Y a b d f ε A B : ℝ} {n j : ℕ}
    (hx : 0 ≤ X) (hX : X ≤ Z) (ha : 0 ≤ a) (hb : a ≤ b)
    (h : j*ε + Y + d ≤ A + B + f) :
    X^n * (a*exp ε)^j * exp Y * exp d ≤
      exp A * exp B * (Z^n * b^j * exp f) := by
  rw [mul_pow a,← Real.exp_natCast_mul]
  have ht := Real.exp_le_exp.mpr h
  rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_add] at ht
  calc
    _ = X^n * a^j * (exp (j*ε) * exp Y * exp d) := by ring
    _ ≤ Z^n * b^j * (exp A * exp B * exp f) :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ hx hX n) (pow_le_pow_left₀ ha hb j)
        (pow_nonneg ha _) (pow_nonneg (hx.trans hX) _)) ht (by positivity)
          (mul_nonneg (pow_nonneg (hx.trans hX) _) (pow_nonneg (ha.trans hb) _))
    _ = _ := by ring

local notation "F₁" => wider F U
local notation "C₁" => m.cost*exp m.loss
local notation "a₁" => m.mark*exp m.loss
local notation "D₁" => Mixed.Magnetic.slope F η

set_option maxHeartbeats 1200000 in
theorem Reserve.spend [Fintype κ] {b : Book κ} {L : Space ℝ →ₗ[ℝ] ℝ}
    {D : Module.End ℝ (κ → ℝ)} {w : Atlas.Space}
    (h : Reserve F K m.loss ζ η)
    (hc : Mixed.Pocket.Cost b L D (F₁) (AddMonoidHom.id ℝ) w K (C₁) H N (a₁) P (D₁))
    (hζ : 0 < ζ) (v : View F c r) (hR : r ≤ R) (g : Graph)
    (hM : itemCost (F₁) K N (C₁) H P (a₁) (D₁) m.loss (stretch F K) ≤ M.cost)
    (ha : m.mark ≤ M.mark) :
    initial (F₁) K (C₁) H N (a₁) P (D₁) m.loss R g *
      Folded.premium m (Folded.side K R (1/8) v.pose g) ≤
      ticket F K m.loss * exp (ζ/2*log (R/r)) * (light M ζ hζ).price R g := by
  have hp := h.positive
  have hu := zero_lt_one.trans_le (hc.rate.large.trans hc.base)
  refine (mul_le_mul_of_nonneg_right (initial_paid hc hp g (v.pos.trans_le hR))
    (Real.exp_pos _).le).trans ?_
  refine powers ?_ hM m.mark_pos.le ha (h.extra v hc.width_pos hR g)
  unfold itemCost
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end

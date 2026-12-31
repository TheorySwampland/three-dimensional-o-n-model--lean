module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pointwise near-contact estimate after subtracting the original
vacuum correlation of the two scalar probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

open MeasureTheory
open Shell (δ)
variable {ν : State} {F : Frame} {B C a q x l u v H G r : ℝ} {g : Primitive.Control}
    {S : Shell F.ν B g} {f ω : Point 2 → ℝ} {z : Site}

def Shell.evenCost (S : Shell ν B g) (C H G : ℝ) :=
  let K := 64^4*C
  let L := S.P.A + transferCost S.P.A S.P.C S.E.p
  S.joint C H G + (S.E.D*K^2*((8*S.W)^(9/4:ℝ)*S.P.C) +
    L*(S.E.C*(8192/(1/8:ℝ))^S.E.p*K^2))

theorem Near.even (h : F.Near S C a q x l u v r H G f ω)
    (hz : ‖F.position z‖ ∈ Icc r (2*r)) :
    |F.pair u v z f ω - ∫ σ, F.interaction z σ ∂F.ν.toMeasure| ≤
      S.evenCost C H G * a^2 * r^(-5+S.η) := by
  have hp := h.standard.prepared
  have hw : 0 < S.W := lt_of_lt_of_le (by norm_num) S.wide.2
  have hj := (RadiusBound.scale h.radius.1 (by positivity : 0 ≤ 8*S.W) (9/4)).right
    S.P.field.positive.le
  rw [mul_assoc (8:ℝ)] at hj
  have ht := transferCost_pos S.P.wall.pos S.P.field.positive
    (by linarith only [S.E.power.2] : S.E.p < 9/4)
  have he := h.frame_ready.vacuum S.P.free h.source S.E hp.room h.start hz
    (mul_le_mul_of_nonneg_right S.wide.1 h.radius.1.le) h.volume (by norm_num)
    hp.scalar hp.inner_scalar (le_refl |F.pair u v z f ω -
      F.mean f (F.mask (S.W*r) 0 f (F.interaction z))|)
  exact he.trans (even_shell h.radius (by norm_num : (0:ℝ) < 1/8) S.gap S.even S.E.base.le
    (add_pos S.P.wall.pos ht).le S.E.price.le (h.common hz) h.wall_price hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end

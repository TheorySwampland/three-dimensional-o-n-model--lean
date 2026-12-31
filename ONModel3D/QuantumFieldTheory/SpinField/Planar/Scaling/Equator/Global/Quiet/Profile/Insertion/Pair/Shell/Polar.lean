module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On the original lattice a bounded radial weight and a first
moment give a summable gain on every near-contact annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

open Critical Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter (Scalar)
open Shell (δ)
variable {ν : State} {F : Frame} {B C a q x l u v H G r : ℝ} {g : Primitive.Control}
    {S : Shell F.ν B g} {f ω : Point 2 → ℝ} {z : Site}

def Shell.polarCost (S : Shell ν B g) (C H G : ℝ) :=
  let p := 2+g.c
  let L := S.P.A + transferCost S.P.A S.P.C p
  2*Count.volumeCost*max (S.joint C H G) 0 +
    L*(g.polarCost*(8192/(1/8:ℝ))^p*(S.Z*(64^4*C)^2))

theorem Near.polar (h : F.Near S C a q x l u v r H G f ω)
    {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)} {T : ℝ} {W : Site → ℝ}
    (ha : Scalar F.A) (hW : F.Radial r W)
    (hg : Primitive.Access g F.ν Y O T)
    (hT : T ≤ log (2*((4096*Count.inner (exp F.t) r:ℕ):ℝ)))
    (hY : ∀ y ∈ Icc (log (2*((4096*Count.inner (exp F.t) r:ℕ):ℝ)))
      (log (Count.inner (exp F.t) (1/8))), Y y ∈ O) (i : Fin 3) :
    |∑ z ∈ Count.annulus (Count.inner (exp F.t) r),
      F.ringMoment W i z * F.pair u v z f ω| ≤
      S.polarCost C H G * a^2 * r^S.η := by
  have hp := h.standard.prepared
  have hm := S.layer hW h.radius.1 hp.room hp.scalar.bounded hp.inner_scalar
  let J := max (S.joint C H G) 0 * a^2 * r^(-(15/4+2*S.η))
  have hj : 0 ≤ J := mul_nonneg (mul_nonneg (le_max_right ..) (sq_nonneg _))
    (rpow_nonneg h.radius.1.le _)
  have hZ := S.layer_pos
  have he := h.frame_ready.polar S.P.free h.source hp.room
    (mul_le_mul_of_nonneg_right S.wide.2 h.radius.1.le) h.volume (by norm_num)
    hp.scalar.bounded hp.inner_scalar ha hW hg hT hY
    (mul_nonneg hZ.le (mul_nonneg (by positivity) (sq_nonneg _))) hm hj
    (fun _ hz => (h.common hz).le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)) (rpow_nonneg h.radius.1.le _))) i
  have ht := transferCost_pos S.P.wall.pos S.P.field.positive g.polar_power.2
  have hv := Count.volumeCost_pos
  exact he.trans (polar_shell h.radius (by norm_num : (0:ℝ) < 1/8) S.gap S.polar
    (mul_nonneg zero_le_two hv.le) (add_pos S.P.wall.pos ht).le g.polarCost_pos.le hZ.le
    ⟨hj,le_rfl⟩ h.wall_price)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end

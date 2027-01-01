module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Selection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the terminal item and mark prices from the volume
factor. The latter sees the complete side at once, and uses a
single supplementary logarithm for the hemisphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded

open Finset Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Real (exp)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Spherical.Projection.Registration.Model F}
    {z w : Atlas.Space} {q : Sphere} {g : Graph} {v : Network.Flow.Family}
    {K R s A : ℝ}

def basic (M : Spherical.Projection.Registration.Model F) (x : Network.Flow.Family) :=
  Mixed.Terminal.fee (M.cost*exp M.loss) (M.mark*exp M.loss) x

def premium (M : Spherical.Projection.Registration.Model F) (u : ℝ) :=
  exp (M.loss * (1+gapRate F.ratio.val*u))

theorem face_price (M : Spherical.Projection.Registration.Model F)
    (hz : ‖z‖ = 1) (q : Sphere) (v : Network.Flow.Family) (s : ℝ) :
    M.price s (face hz q v) = basic M v * premium M ((face hz q v).gap s) := by
  rw [Projection.Registration.Model.price,Projection.Registration.Model.extent,face_count]
  change M.cost^v.1 * M.mark^(count v.2) * exp
    (M.loss*(1+v.1+count v.2+gapRate F.ratio.val*(face hz q v).gap s)) = _
  simp only [basic,Mixed.Terminal.fee,premium,mul_pow,← Real.exp_natCast_mul]
  rw [show M.loss*(1+(v.1:ℝ)+count v.2+gapRate F.ratio.val*(face hz q v).gap s) =
    v.1*M.loss + count v.2*M.loss +
      M.loss * (1+gapRate F.ratio.val*(face hz q v).gap s) by ring,
    Real.exp_add,Real.exp_add]
  ring

def side (K R s : ℝ) (q : Sphere) (g : Graph) :=
  32^3 * ((16*K)^3 * (8^3*g.gap R + supplement (16*K*(32*s/q.2.val)*R)))

theorem side_price (M : Spherical.Projection.Registration.Model F) (hz : ‖z‖ = 1)
    (hv : Selected {F with protect := A} g w K v) (hk : 0 < K)
    (hw : ‖w‖ = 1) (h : g.Safe F.ratio.val w) (hR : 0 < R)
    (hf : ∀ i, dist (g.point i) (-w) ≤ R)
    (hx : ∀ i, QFTInfra.Foundation.radius (q.2.val • (v.2 i).center + q.1) ≤ 2)
    (hs : 0 ≤ s) (hr : s ≤ 1/8) :
    M.price s (face hz q v) ≤ basic M v * premium M (side K R s q g) := by
  have hq : 0 < q.2.val := q.2.property
  have hp := (face_gap hz q v hx hs hr).trans (mul_le_mul_of_nonneg_left
    (hv.gap (by positivity) h hw hR hf (by positivity : 0 ≤ 32*s/q.2.val)) (by positivity))
  have hc := M.cost_pos
  have hm := M.mark_pos
  rw [face_price]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by unfold basic Mixed.Terminal.fee; positivity)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (gapRate_pos _).le)) M.loss_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end

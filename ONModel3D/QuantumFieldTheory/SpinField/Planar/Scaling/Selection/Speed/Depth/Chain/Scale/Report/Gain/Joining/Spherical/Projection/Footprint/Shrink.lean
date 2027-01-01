module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Narrow the local pure family before the spherical similarity.
The new separation pays a factor of five for chart distortion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} {F F' : Frame κ} {u s K C ε : ℝ}
    {v : Space} {ρ a : Spacing} {M : Model F}

structure Narrow (M : Model F) (F' : Frame κ) (s : ℝ) (a : Spacing) : Prop where
  protect : 0 ≤ F'.protect
  period : F.period = F'.period
  tiny : 5*(M.guard*a.val) ≤ s*F'.protect
  small : a.val ≤ s
  short : s ≤ 1/8
  tuned : ∃ j : ℤ, a.val = F'.period^j

namespace Narrow

variable (h : Narrow M F' s a) (w : Slot.Local F' u)

include h in
theorem extent (x : Item) :
    5*(M.guard*(Micro.narrow s a x).last F.ratio.val) ≤
      s*(F'.protect*x.last F'.ratio.val) := by
  rw [Micro.narrow_last,← mul_assoc M.guard,← mul_assoc 5,← mul_assoc s]
  exact mul_le_mul h.tiny (Item.first_le F'.ratio_ge _) x.first_pos.le
    (mul_nonneg (a.property.le.trans h.small) h.protect)

include h in
theorem small_size (hu : u < 1/2) (i : Fin w.val.1) :
    radius (Micro.narrow s a (w.val.2 i)).center +
      5*(M.guard*(Micro.narrow s a (w.val.2 i)).last F.ratio.val) < 1/8 := by
  have hs := a.property.trans_le h.small
  rw [Micro.narrow_center,Stress.Geometry.radius_smul hs.le]
  have hp := Current.Multiple.radius_le_norm (w.val.2 i).center
  have he : radius (w.val.2 i).center + F'.protect*(w.val.2 i).last F'.ratio.val < 1 := by
    linarith only [hp,w.property.2.2 i,hu,mul_nonneg h.protect ((w.val.2 i).last_pos F'.ratio_ge).le]
  refine lt_of_le_of_lt (add_le_add le_rfl (h.extent _)) ?_
  rw [← mul_add]
  exact (mul_lt_of_lt_one_right hs he).trans_le h.short

include h in
theorem bounded (hu : u < 1/2) (i : Fin w.val.1) :
    radius (Micro.narrow s a (w.val.2 i)).center ≤ 4 := by
  have hp := mul_pos (zero_lt_one.trans_le M.guard_pos)
    ((Micro.narrow s a (w.val.2 i)).last_pos F.ratio_ge)
  linarith only [hp,h.small_size w hu i]

include h in
theorem apart (hw : Plain w.val) (i j : Fin w.val.1) (hij : i ≠ j) :
    let z := (Micro.shrink s a w.val).2
    5*(M.guard*(z i).last F.ratio.val) + 5*(M.guard*(z j).last F.ratio.val) <
      radius ((z i).center-(z j).center) := by
  have hn (k l : Fin w.val.1) :
      ¬Within F'.protect F'.ratio.val (w.val.2 k) (w.val.2 l) := by
    rw [Within,Micro.no_hole _ (hw l)]
    exact not_lt.mpr (add_nonneg (Mobius.radius_nonneg _)
      (mul_nonneg h.protect (Item.last_pos F'.ratio_ge _).le))
  have hl := (w.property.1 hij).resolve_right (not_or.mpr ⟨hn i j,hn j i⟩)
  have hs := a.property.trans_le h.small
  refine lt_of_le_of_lt (add_le_add (h.extent _) (h.extent _)) ?_
  change _ < radius ((Micro.narrow s a (w.val.2 i)).center-(Micro.narrow s a (w.val.2 j)).center)
  rw [Micro.narrow_center,Micro.narrow_center,← smul_sub,Stress.Geometry.radius_smul hs.le,← mul_add]
  exact mul_lt_mul_of_pos_left hl hs

end Narrow

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

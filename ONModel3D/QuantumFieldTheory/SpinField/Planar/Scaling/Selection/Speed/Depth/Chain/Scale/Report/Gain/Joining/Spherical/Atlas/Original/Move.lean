module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Deck
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Measure

/-! Place and shorten the unmarked diagram without losing the
site index. All changes in magnetic units are measured explicitly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Metric MeasureTheory Finset
open scoped Classical

namespace Original
open Slot (Local)
variable {κ : Type} {F : Frame κ} {u τ : ℝ}
    {s : Resolution} {m : ℕ} {i : Fin (s.count m)}

namespace Guard

variable (g : Guard s m i τ F.protect)

def leg (x : Item) : Mark.Leg :=
  (center s m i x.center,⟨g.factor x.first * (speed s m i x.center * x.first),
    mul_pos (g.factor_pos _) (mul_pos (speed_pos ..) x.first_pos)⟩,x.color)

def transfer (w : Family) : Family := ⟨w.1,fun j => .inl (g.leg (w.2 j))⟩

theorem measurable_factor : Measurable g.factor :=
  (Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const).div_const _

theorem measurable_leg : Measurable g.leg := by
  have hx := Item.measurable_center
  have hp := (continuous_local s m i).measurable.comp hx
  have hm : Measurable (fun x : Item => center s m i x.center) :=
    Mixed.measurable_change measurable_const measurable_const hp
  have hu : Measurable (fun x : Item => speed s m i x.center) :=
    ((unit_smooth.continuous.measurable.comp hp).div
      (unit_smooth.continuous.measurable.comp hm)).mul_const _
  have hr := Item.measurable_first
  exact hm.prodMk (((g.measurable_factor.comp hr).mul (hu.mul hr)).subtype_mk.prodMk
    Item.measurable_color)

theorem measurable_transfer : Measurable g.transfer :=
  measurable_family fun n => (measurable_mk n).comp (measurable_pi_iff.mpr fun j =>
    measurable_inl.comp (g.measurable_leg.comp (measurable_pi_apply j)))

theorem plain (w : Family) : Plain (g.transfer w) := fun _ => rfl

theorem unit_eq (x : Item) :
    (g.leg x).2.1.val = g.factor x.first * (s.post m i x.pin).2.1.val := by
  change g.factor x.first * (speed s m i x.center * x.first) = _
  unfold speed
  rw [mul_assoc _ (s.pitch m Column.windowRadius).val]
  cases x <;> rfl

theorem centers (x : Item) : (g.leg x).1 = (s.post m i x.pin).1 := by
  cases x <;> rfl

theorem colors (x : Item) : (g.leg x).2.2 = (s.post m i x.pin).2.2 := by
  cases x <;> rfl

end Guard
end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end

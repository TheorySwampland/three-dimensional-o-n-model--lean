module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Tone

/-! A variable centre and a lattice scale produce a measurable diagram. The dependence on the old diagram enters only through the capped clearance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

open Critical (Spacing)
open Stress.Geometry (radius_smul)
open Network.Flow.Slot (scale scale_val scale_le_one)
open Letter.Period.Magnetic.Placement (place translate center_shift first_shift marks_shift)
variable {y : Point 2} {a : Spacing}


theorem shift_measurable (x : Item) :
    Measurable fun z : Point 2 => Letter.Period.Magnetic.Placement.shift z x := by
  cases x with
  | inl q => exact measurable_inl.comp ((measurable_const.add measurable_id).prodMk measurable_const)
  | inr q => exact measurable_inr.comp ((measurable_const.add measurable_id).prodMk measurable_const)

theorem branch_measurable (F : Frame κ) (i : Fin F.ends.count) (n : ℕ) :
    Measurable fun p : Point 2 × ℤ => branch F i p.1 (F.tone p.2) n := by
  refine measurable_from_prod_countable_left fun k => ?_
  let t := Slot.shrinkBy (F.tone k) (Slot.arm F n (F.lowWord i))
  exact (measurable_mk t.1).comp (measurable_pi_iff.mpr fun j => shift_measurable (t.2 j))

def added (F : Frame κ) (i : Fin F.ends.count) (T b : ℝ) (n : ℕ)
    (w : Flow.Family) (z : Space) :=
  Flow.join w (branch F i (WithLp.ofLp z) (tone F T b w z) n)

theorem added_measurable (F : Frame κ) (i : Fin F.ends.count) (T b : ℝ) (n : ℕ) :
    Measurable fun p : Flow.Family × Space => added F i T b n p.1 p.2 := by
  have he : Measurable fun y : Space => WithLp.ofLp y :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable
  exact measurable_join.comp (measurable_fst.prodMk ((branch_measurable F i n).comp
    ((he.comp measurable_snd).prodMk (F.measurable_octave.comp
      ((cap_measurable b).div_const T)))))

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end

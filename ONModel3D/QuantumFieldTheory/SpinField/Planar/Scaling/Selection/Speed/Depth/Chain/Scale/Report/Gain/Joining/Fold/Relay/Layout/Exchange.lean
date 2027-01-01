module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Evaluate

/-! Exchange the two menus on each pair of outcomes before summing.
The scalar mass is taken in the same table as all signed coefficients. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Menu

open Finset PowerSeries WordJet
open Magnetic.Word.Fold.Relay (discrete)
open scoped Classical

variable {A : Type} [Fintype A] {S : Finset Site}

theorem difference (L R : Menu (↥S → A)) (Q : Model (↥S → A)) :
    Q.law (L.value * R.value) - C (Q.mass (L.observed * R.observed)) =
      ∑ i, C (L.w i) * ∑ t, C (R.w t) *
        (Q.law (report ((L.p i).join (R.p t)) (fun y => L.f i y.1 * R.f t y.2)) -
          Q.mean ((L.p i).join (R.p t)) (fun y => C (L.g i y.1 * R.g t y.2))) := by
  rw [value_mul,observed_mul,map_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,← mul_sub,mul_comm (report _ _) _,value_mul,
    mul_comm (discrete _ _) _,observed_mul,map_sum,← sum_sub_distrib]
  refine congrArg (C (L.w i) * ·) (sum_congr rfl fun t _ => ?_)
  rw [map_mul,← mul_sub,mul_comm (report _ _) _,report_mul,
    mul_comm (discrete _ _) _,mean_pair]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Menu

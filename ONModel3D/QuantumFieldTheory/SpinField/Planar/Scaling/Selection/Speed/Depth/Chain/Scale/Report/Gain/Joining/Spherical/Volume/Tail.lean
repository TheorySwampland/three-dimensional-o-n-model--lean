module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Envelope

/-! A single auxiliary label controls the loss coming from large Euclidean balls whose radius is comparable with the distance to the chart origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

open Network.Volume (balls mass center dist_center unitVolume unitVolume_pos)

def polar (y : Point 2) := max (radius y) 2

def tail (D : ℝ) (y : Point 2) :=
  if polar y < D then ENNReal.ofReal (((polar y)^3)⁻¹) else 0

theorem tail_bound {D : ℝ} (hD : 2 ≤ D) :
    (∫⁻ y, tail D y) ≤ ENNReal.ofReal
      (3*(unitVolume*Real.log (D/2)) + unitVolume) := by
  let q := fun _ : Unit => (0 : Point 2)
  let c := fun _ : Unit => (2:ℝ)
  let U := {y | Network.Flow.reach q c y < D}
  let k := fun y => ENNReal.ofReal (((Network.Flow.reach q c y)^3)⁻¹)
  have hu : MeasurableSet U := measurableSet_lt Network.Flow.measurable_reach measurable_const
  have hk : Measurable k :=
    ((Network.Flow.measurable_reach.pow_const 3).inv).ennreal_ofReal
  have ht : tail D = (U.indicator k) ∘ center := by
    funext y
    have he : Network.Flow.reach q c (center y) = polar y := by
      obtain ⟨i,hi⟩ := Network.Flow.reach_attained (z := q) (s := c) (center y)
      rw [hi]
      change max (dist (center y) (center 0)) 2 = polar y
      rw [dist_center,sub_zero]
      rfl
    simp only [Function.comp_apply,U,indicator,k,mem_ofPred_eq,tail,he]
  have hpos : 0 < D := two_pos.trans_le hD
  have hb : balls q c D = ball (center 0) D := by
    ext y
    exact ⟨fun hy => (mem_iUnion.mp hy).elim fun _ h => h.2,
      fun hy => mem_iUnion.mpr ⟨(),hD,hy⟩⟩
  have he : (∫⁻ y, tail D y) = ∫⁻ y, U.indicator k y := by
    rw [ht]
    exact (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp (hk.indicator hu)
  rw [he,lintegral_indicator hu]
  refine (Network.Flow.bulk_bound (z := q) (s := c) (fun _ => two_pos)
    hu (fun _ h => h)).trans_eq ?_
  rw [Network.Volume.mass,hb,Network.Volume.ball_volume _ hpos,
    show Network.Volume.omega q c D = _ from Network.Flow.omega_single 0 two_pos hD,
    inv_mul_cancel_left₀ (pow_ne_zero _ hpos.ne')]

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end

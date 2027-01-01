module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The chart near a deleted pole has a variable inner radius.
The radial integral starts at that radius. It therefore costs
a logarithm of the ratio of the occupied scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded

open QFTInfra.Foundation (Point)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology
open Spherical.Atlas Spherical.Atlas.Gap
open Network.Volume (balls dist_center unitVolume unitVolume_pos)

variable {ι : Type} [Fintype ι] {p : ι → Spherical.Atlas.Space} {a : ι → ℝ}
    {x : ι → Point 2} {t : ι → ℝ} {z : Spherical.Atlas.Space} {D R U : ℝ}

def radial (U D : ℝ) (y : Point 2) :=
  if max (QFTInfra.Foundation.radius y) U < D then ENNReal.ofReal (((max (QFTInfra.Foundation.radius y) U)^3)⁻¹) else 0

theorem radial_bound (hU : 0 < U) (hD : U ≤ D) :
    (∫⁻ y, radial U D y) ≤ ENNReal.ofReal
      (3*(unitVolume*Real.log (D/U)) + unitVolume) := by
  let q := fun _ : Unit => (0 : Point 2)
  let c := fun _ : Unit => U
  let S := {y | Network.Flow.reach q c y < D}
  let k := fun y => ENNReal.ofReal (((Network.Flow.reach q c y)^3)⁻¹)
  have hs : MeasurableSet S := measurableSet_lt Network.Flow.measurable_reach measurable_const
  have hk : Measurable k :=
    ((Network.Flow.measurable_reach.pow_const 3).inv).ennreal_ofReal
  have ht : radial U D = (S.indicator k) ∘ Network.Volume.center := by
    funext y
    have he : Network.Flow.reach q c (Network.Volume.center y) = max (QFTInfra.Foundation.radius y) U := by
      obtain ⟨i,hi⟩ := Network.Flow.reach_attained (z := q) (s := c) (Network.Volume.center y)
      rw [hi]
      change max (dist (Network.Volume.center y) (Network.Volume.center 0)) U = _
      rw [dist_center,sub_zero]
    simp only [Function.comp_apply,S,indicator,k,mem_ofPred_eq,radial,he]
  have hp := hU.trans_le hD
  have hb : balls q c D = ball (Network.Volume.center 0) D := by
    ext y
    exact ⟨fun hy => (mem_iUnion.mp hy).elim fun _ h => h.2,
      fun hy => mem_iUnion.mpr ⟨(),hD,hy⟩⟩
  have he : (∫⁻ y, radial U D y) = ∫⁻ y, S.indicator k y := by
    rw [ht]
    exact (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp (hk.indicator hs)
  rw [he,lintegral_indicator hs]
  refine (Network.Flow.bulk_bound (z := q) (s := c) (fun _ => hU)
    hs (fun _ h => h)).trans_eq ?_
  rw [Network.Volume.mass,hb,Network.Volume.ball_volume _ hp,
    show Network.Volume.omega q c D = _ from Network.Flow.omega_single 0 hU hD,
    inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne')]

theorem outside (hz : ‖z‖ = 1) (hR : 0 < R) (hR' : R ≤ 1)
    (y : Point 2) (hy : dist (chart z y) (-z) ≤ R) :
    2*R⁻¹ ≤ QFTInfra.Foundation.radius y := by
  have hh := pow_le_pow_left₀ dist_nonneg hy 2
  rw [pole_sq hz,Spherical.Atlas.unit,← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
  apply le_of_sq_le_sq _ (Network.Mobius.radius_nonneg y)
  rw [mul_pow,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [hh,pow_le_pow_left₀ hR.le hR' 2]

theorem interior (hz : ‖z‖ = 1) (hR : 0 < R) (y : Point 2)
    (hy : R⁻¹ ≤ QFTInfra.Foundation.radius y) : chart z y ∈ ball (-z) (8*R) := by
  have hh := (mul_le_mul_of_nonneg_right hy dist_nonneg).trans (radius_pole hz y)
  rw [inv_mul_le_iff₀ hR] at hh
  rw [mem_ball]
  linarith only [hh,hR]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evaluate the reference pair at its exact lattice separation. This
retains the ratio of the two spin scales, which is lost if the inverse
pair is bounded just by a power of the survey radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian Real
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_sq leg_pos Growth)
open Equator.Rigid (axialUnit axialUnit_exact)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical

variable {ν : State} {N D l : ℕ} {a b B C η u : ℝ}
    {q : Spacing} {F : Observable}

private theorem lower_leg (hν : IsFreeBoundaryState betaChi ν)
    (hq : meshRadius q = D) (ha : 0 < a) (hb : a ≤ b * leg ν l)
    (hu : b / (axialUnit hν q).val / 2 ≤ √u) :
    leg ν D ≤ (4/a) * √u * leg ν l := by
  let Z := (axialUnit hν q).val
  have hz : 0 < Z := (axialUnit hν q).property
  have hp := leg_pos hν D
  have hl := leg_pos hν l
  have hf := pos_of_mul_pos_left (ha.trans_le hb) hl.le
  have hv : Z * leg ν D ≤ 2 := by
    rw [← hq]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,leg_sq hν]
    unfold Z
    linarith only [axialUnit_exact hν q]
  have hw : b / Z ≤ 2 * √u := (div_le_iff₀' two_pos).mp hu
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ha]
  calc
    _ ≤ leg ν D * (b * leg ν l) := mul_le_mul_of_nonneg_left hb hp.le
    _ = Z * leg ν D * (b / Z) * leg ν l := by field_simp
    _ ≤ 2 * (2 * √u) * leg ν l :=
      mul_le_mul_of_nonneg_right (mul_le_mul hv hw (div_pos hf hz).le zero_le_two) hl.le
    _ = _ := by ring

set_option maxHeartbeats 620000 in
theorem reference_lower (hν : IsFreeBoundaryState betaChi ν)
    (hc : Cube.Cost ν C) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hn : 1 ≤ N) (hd : 16*N ≤ D) (hq : meshRadius q = D)
    (ha : 0 < a) (hb : a ≤ b * leg ν l)
    (hF : Continuous F) (hFs : DependsOn F (box N : Set Site))
    (hu : u = pair ν F F D) (he : 0 ≤ η) (he' : η ≤ 1)
    (hs : loss C B * η ≤ 1/2)
    (hx : Good N (predict N ((axialUnit hν q).val • spinAt 0 0)) B)
    (hf : Good N ((b / (axialUnit hν q).val)⁻¹ • predict N F -
      predict N ((axialUnit hν q).val • spinAt 0 0)) (B*η)) :
    leg ν D ≤ (4/a) * √u * leg ν l := by
  let X := (axialUnit hν q).val • spinAt 0 0
  have hX : Continuous X := continuous_const.smul (continuous_spinAt 0 0)
  have hXs : DependsOn X (box N : Set Site) :=
    fun _ _ e => congrArg ((axialUnit hν q).val * ·) (spinAt_local (WallGate.origin_mem N) 0 e)
  have hp : pair ν X X D = 1 := by
    have h₀ := axial hν q D
    dsimp only at h₀
    rw [hq,sub_self] at h₀
    exact h₀
  have hb' := pos_of_mul_pos_left (ha.trans_le hb) (leg_pos hν l).le
  have hr := ratio hν hc hC hn hd hF hFs hu (div_pos hb' (axialUnit hν q).property)
    hX hXs hX hXs hp hx hx hf hf (zero_le_one.trans hB) he he' hs
  exact lower_leg hν hq ha hb hr.lower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end

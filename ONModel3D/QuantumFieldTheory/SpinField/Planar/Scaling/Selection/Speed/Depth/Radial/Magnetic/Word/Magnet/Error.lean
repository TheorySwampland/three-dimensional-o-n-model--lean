module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Axis

/-! Combine a magnetic charge estimate with a displaced point estimate before dividing by the measured reference pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos Growth)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical Topology
variable {ν : State} {M C B α b K U : ℝ} {r N s l d k : ℕ} {X Y : Observable}

open Survey (axis)
open StatisticalMechanics (shift)
open Real
open Meet.Marker (Second word)
open Meet.Calibration (Ratio)
variable {x : Site} {D : ℕ} {η u : ℝ} {F G : Observable}

open Equator.Rigid (axialUnit axialUnit_exact)
open Critical.Interaction
open Recovery.Letter
variable {Z a P W E T c : ℝ} {i : Fin 2} {l' : ℕ}

theorem charge_cost (hν : IsFreeBoundaryState betaChi ν)
    (hl : 1 ≤ l) (hn : 1 ≤ N) (ha : 0 < a) (hb : 0 < b)
    (hz : 0 < Z) (hc : a ≤ b * leg ν l) (hd : Z * leg ν N ≤ W) (hp : 0 ≤ P) :
    |(b/Z)⁻¹| * (P * Single.price ν α l N) ≤ W * P / a * Single.gain α l N := by
  have hl' := leg_pos hν l
  rw [abs_of_pos (inv_pos.mpr (div_pos hb hz)),inv_div,Single.price,
    show Z/b * (P * (leg ν N / leg ν l * Single.gain α l N)) =
      Z * leg ν N * P / (b * leg ν l) * Single.gain α l N by ring]
  exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_left
    (mul_nonneg (mul_pos hz (leg_pos hν N)).le hp) ha hc).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hp) ha.le))
    (Single.gain_pos α hl hn).le

theorem point_cost (hz : 0 < Z) (hd : Z * leg ν N ≤ W) (ht : 0 ≤ T) :
    |Z| * (T * leg ν N * √((r:ℝ)/N)) ≤ W * T * √((r:ℝ)/N) := by
  rw [abs_of_pos hz,← mul_assoc,← mul_assoc,mul_right_comm Z]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd ht) (sqrt_nonneg _)

theorem error (hν : IsFreeBoundaryState betaChi ν)
    (hl : 1 ≤ l) (hn : 1 ≤ N) (ha : 0 < a) (hb : 0 < b)
    (hz : 0 < Z) (hc : a ≤ b * leg ν l) (hd : Z * leg ν N ≤ W)
    (hp : 0 ≤ P) (ht : 0 ≤ T)
    (hf : Good N (F - b • X) (P * Single.price ν α l N))
    (hg : Good N (Y - X) (T * leg ν N * √((r:ℝ)/N)))
    (he : Single.gain α l N ≤ η) (hr : √((r:ℝ)/N) ≤ η) :
    Good N ((b/Z)⁻¹ • F - Z • Y) ((2*(W*P/a + W*T)) * η) := by
  have hw := (mul_pos hz (leg_pos hν N)).le.trans hd
  have hh := Single.price_pos hν α hl hn
  have hv := leg_pos hν N
  have heq : (b/Z)⁻¹ • F - Z • Y =
      (b/Z)⁻¹ • (F - b • X) + (-Z) • (Y - X) := by
    rw [smul_sub,smul_sub,smul_smul,inv_div,div_mul_cancel₀ _ hb.ne',neg_smul,neg_smul]
    abel
  rw [heq]
  have h := combine (scale hf (b/Z)⁻¹) (scale hg (-Z)) (by positivity) (by positivity)
  rw [abs_neg] at h
  refine h.enlarge (by positivity) ?_
  rw [mul_assoc 2 (W*P/a + W*T),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    ((charge_cost hν hl hn ha hb hz hc hd hp).trans (mul_le_mul_of_nonneg_left he (by positivity)))
    ((point_cost hz hd ht).trans (mul_le_mul_of_nonneg_left hr (by positivity)))) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end

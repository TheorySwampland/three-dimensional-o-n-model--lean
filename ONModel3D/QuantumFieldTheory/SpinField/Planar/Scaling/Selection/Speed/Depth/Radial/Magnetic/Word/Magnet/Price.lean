module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Measured

/-! Paying the physical magnetic unit uses only the ratio between the two wall radii. -/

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

theorem charge_price (h : Growth ν α C) (a₀ : 0 < a)
    (hl : 1 ≤ l) (hn : l ≤ N) (hb : 0 < b) (hz : 0 < Z)
    (hc : a ≤ b * leg ν l) (hd : Z * leg ν N ≤ W) :
    2 * (b / Z)⁻¹ ≤ (2*C*W/a) * ((N:ℝ)/l) := by
  have hC := h.constant_pos
  have h₁ := mul_le_mul_of_nonneg_left (Single.leg_le h hl hn) hz.le
  have h₂ := mul_le_mul_of_nonneg_left hd (mul_nonneg hC.le
    (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg l)))
  rw [inv_div,← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ hb a₀]
  calc
    _ ≤ 2 * Z * (b * leg ν l) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2*b*(Z*leg ν l) := by ring
    _ ≤ 2*b*(Z*(C*((N:ℝ)/l)*leg ν N)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = 2*b*(C*((N:ℝ)/l)*(Z*leg ν N)) := by ring
    _ ≤ 2*b*(C*((N:ℝ)/l)*W) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

theorem direct (hn : 1 ≤ N) (hx : Continuous X) (hs : DependsOn X (box N : Set Site))
    (hb : ∀ σ, |predict N X σ| ≤ B) : Good N (predict N X) B := by
  have hc := predict_continuous N hx
  refine ⟨hc,predict_depends hn hx hs,?_⟩
  unfold Cube.avg
  refine (integral_mono_of_nonneg (.of_forall (fun _ => sq_nonneg _))
    (integrable_const (B^2)) (.of_forall fun σ => ?_)).trans_eq (by simp)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb σ) 2

theorem direct_point (h : Growth ν α C) (hc : UniformCenter ν M) (hm : 0 < M)
    (hn : 2 ≤ N) (hr : 2*r ≤ N) (hx : x ∈ box r) (hz : 0 < Z)
    (hd : Z * leg ν N ≤ W) (i : Fin 2) :
    Good N (predict N (Z • spinAt x i)) (M * (C*3) * W) := by
  have hC := h.constant_pos
  have hs := spinAt_local (Critical.Cut.box_subset (show r ≤ N by omega) hx) i
  have ht := remote h hc hm hn (Critical.Cut.box_subset (show r ≤ N/2 by omega) hx) i
  rw [scaled]
  have hu := scale (direct (by omega : 1 ≤ N) (continuous_spinAt x i) hs ht) Z
  rw [abs_of_pos hz] at hu
  have hl := leg_pos h.free N
  refine hu.enlarge (by positivity) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end

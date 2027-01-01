module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Error

/-! Rescale the one-point estimate by the actual measured mass and pay the same exponential loss. -/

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

theorem normalized_error (h : Ratio (√u) b (P*η))
    (he : 0 ≤ η) (hb : 0 ≤ B) (hf : Good N (b⁻¹ • F - X) (B*η))
    (hx : Good N X B) :
    Good N ((√u)⁻¹ • F - X) ((2*(2*B + 2*P*B))*η) := by
  have h₁ := h.positive
  have h₂ := h.leading
  have hv : 0 < b / √u := div_pos h₂ h₁
  have ht : (√u)⁻¹ • F - X =
      (b / √u) • (b⁻¹ • F - X) + (b/√u - 1) • X := by
    rw [smul_sub,smul_smul,show b / √u * b⁻¹ = (√u)⁻¹ by field_simp,sub_smul,one_smul]
    abel
  rw [ht]
  have hh := combine (scale hf (b/√u)) (scale hx (b/√u-1)) (by positivity) (by positivity)
  refine hh.enlarge (by positivity) ?_
  rw [abs_of_pos hv]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right h.upper (mul_nonneg hb he))
    (mul_le_mul_of_nonneg_right h.inverse hb)) zero_le_two).trans_eq (by ring)

theorem unit_bound (hν : IsFreeBoundaryState betaChi ν) (q : Spacing)
    (h : Growth ν α C) (hn : 1 ≤ N)
    (hl : N ≤ meshRadius q) (hr : (meshRadius q:ℝ) ≤ K*N) :
    (axialUnit hν q).val * leg ν N ≤ 2*(C*K) := by
  have hz := (axialUnit hν q).property
  have ht : (axialUnit hν q).val * leg ν (meshRadius q) ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Equator.Window.Ramp.Budget.Plan.Scale.leg_sq hν]
    linarith only [axialUnit_exact hν q]
  have hp := (div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < N)).mpr hr
  have hk : 0 < K :=
    pos_of_mul_pos_left ((Nat.cast_pos.mpr (hn.trans hl)).trans_le hr) (Nat.cast_nonneg _)
  have hc := h.constant_pos
  refine (mul_le_mul_of_nonneg_left ((Single.leg_le h hn hl).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le)
      (leg_pos hν _).le)) hz.le).trans ?_
  rw [mul_left_comm,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end

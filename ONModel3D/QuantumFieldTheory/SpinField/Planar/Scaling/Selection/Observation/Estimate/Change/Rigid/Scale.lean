module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Center

/-! # Separate powers of the mesh, radius and dimension from the marked variation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local

open Response.Price (motionSlots)

variable {h a B c D R K E G X : ℝ} {m L : ℕ}

def momentFactor (a B : ℝ) (m : ℕ) :=
  1 + coefficient a B (centerCost a B m) m +
    Real.sqrt (Real.sqrt (Report.markCost a B (centerCost a B m) m))

def constant (a B : ℝ) (m : ℕ) :=
  (4 * 216 * 50000 * 18 * 16 +
    144 * (2412 * 18 + 36) * (2 * (6 * 16) ^ 3 * 2 * 16 + 1)) * momentFactor a B m

theorem momentFactor_pos (a B : ℝ) (m : ℕ) : 0 < momentFactor a B m := by
  have hc := coefficient_nonneg a B (centerCost a B m) m
  unfold momentFactor
  positivity

theorem constant_pos (a B : ℝ) (m : ℕ) : 0 < constant a B m := by
  have hc := momentFactor_pos a B m
  unfold constant
  positivity

private theorem mark_le (hc : |c| ≤ centerCost a B m) :
    Report.markCost a B c m ≤ Report.markCost a B (centerCost a B m) m := by
  have he := hc.trans (le_abs_self _)
  unfold Report.markCost
  gcongr

theorem coefficient_le (hc : |c| ≤ centerCost a B m) :
    coefficient a B c m ≤ momentFactor a B m := by
  unfold momentFactor
  refine le_trans ?_ (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  unfold coefficient
  gcongr
  exact mark_le hc

private def common (h a B : ℝ) (m L : ℕ) (D E : ℝ) :=
  h⁻¹ ^ 3 * (momentFactor a B m * D ^ 4 *
    (Real.sqrt (Real.sqrt E) + Real.exp (-((L : ℝ) ^ 2) / 4)))

private theorem compare_channel (hh : 0 < h) (hc : |c| ≤ centerCost a B m) :
    channelPrice h a B c m D E ≤ 16 * common h a B m L D E := by
  have hm := momentFactor_pos a B m
  have hp := coefficient_nonneg a B c m
  unfold channelPrice price
  refine le_trans (b := h⁻¹ ^ 3 * (momentFactor a B m * (D + D) ^ 4 *
    (Real.sqrt (Real.sqrt E) + Real.exp (-((L : ℝ) ^ 2) / 4)))) ?_ ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_right (coefficient_le hc) (by positivity))
      (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity) (by positivity))
      (by positivity)
  unfold common
  exact le_of_eq (by ring)

private theorem compare_motion (hh : 0 < h) (hs : h ≤ 1) (hd : 1 ≤ D)
    (hc : |c| ≤ centerCost a B m) :
    Report.motionPrice a B c m L ≤ common h a B m L D E := by
  have hm := coefficient_nonneg a B (centerCost a B m) m
  have hw : Real.sqrt (Real.sqrt (Report.markCost a B c m)) ≤ momentFactor a B m :=
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (mark_le hc))).trans
      (le_add_of_nonneg_left (by positivity))
  have hn := momentFactor_pos a B m
  unfold Report.motionPrice common
  rw [mul_comm]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ((one_le_inv₀ hh).mpr hs)))
  exact mul_le_mul (hw.trans (le_mul_of_one_le_right hn.le (one_le_pow₀ hd)))
    (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)

private theorem sum_scaled (hh : 0 < h) (hd : 1 ≤ D) (hr : 1 ≤ R) (hk : 0 ≤ K)
    (hx : 0 ≤ X) (hy : channelPrice h a B c m D E ≤ 16 * X) :
    (D + 1) * sumPrice h a B c m D R (18 * K) E ≤
      (4 * 216 * 50000 * 18 * 16) * K * R ^ 6 * D ^ 4 * X := by
  unfold sumPrice unitPrice
  rw [mul_right_comm (h⁻¹ ^ 3)]
  have hm := mul_le_mul hy (le_refl (50000 * (18*K) * R ^ 3)) (by positivity) (by positivity)
  refine le_trans (mul_le_mul (show D + 1 ≤ 2 * D by linarith)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)) zero_le_two)
      ?_ (by positivity)) ?_
  · unfold price
    have hc := coefficient_nonneg a B c m
    positivity
  calc
    _ = (4 * 216 * 50000 * 18 * 16) * K * R ^ 3 * D ^ 4 * X := by ring
    _ ≤ _ := by gcongr; norm_num

private theorem shift_scaled (hh : 0 < h) (hd : 1 ≤ D) (hr : 1 ≤ R) (hk : 0 ≤ K)
    (hx : 0 ≤ X) (hy : channelPrice h a B c m D E ≤ 16 * X)
    (hg : G ≤ X) :
    144 * D ^ 2 * rigidCost R (18 * K) (6 * K) * (shiftPrice h a B c m D R E + G) ≤
      (144 * (2412 * 18 + 36) * (2 * (6 * 16) ^ 3 * 2 * 16 + 1)) * K * R ^ 6 * D ^ 4 * X := by
  have hc := coefficient_nonneg a B c m
  have hu : 0 ≤ channelPrice h a B c m D E := by unfold channelPrice price; positivity
  have hs : motionSlots R ≤ 16 * R := by unfold motionSlots; linarith
  have hp : 0 ≤ motionSlots R := by unfold motionSlots; positivity
  have hm : rigidCost R (18*K) (6*K) ≤ (2412 * 18 + 36) * K * R ^ 3 := by
    unfold rigidCost
    linarith only [le_mul_of_one_le_right hk (one_le_pow₀ (n := 3) hr)]
  have ht : shiftPrice h a B c m D R E ≤
      (2 * (6 * 16) ^ 3 * 2 * 16) * D ^ 2 * R ^ 3 * X := by
    unfold shiftPrice axisPrice
    calc
      _ ≤ (2*D) * ((6*(16*R))^3 * (2*(16*X))) := by gcongr; linarith
      _ = (2 * (6 * 16) ^ 3 * 2 * 16) * D * R ^ 3 * X := by ring
      _ ≤ _ := by gcongr; exact le_self_pow₀ hd (by decide)
  have hg' := hg.trans (le_mul_of_one_le_left hx
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hd) (one_le_pow₀ (n := 3) hr)))
  have hn : 0 ≤ rigidCost R (18*K) (6*K) := by unfold rigidCost; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ht hg') (by positivity)) ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
    (by positivity)).trans_eq ?_
  ring

theorem budget_le (hh : 0 < h) (hs : h ≤ 1) (hd : 1 ≤ D) (hr : 1 ≤ R)
    (hk : 0 ≤ K) (hc : |c| ≤ centerCost a B m) :
    budget h a B c m D R (18 * K) (6 * K) E (Report.motionPrice a B c m L) ≤
      constant a B m * K * R ^ 6 * D ^ 8 * h⁻¹ ^ 3 *
        (Real.sqrt (Real.sqrt E) + Real.exp (-((L : ℝ) ^ 2) / 4)) := by
  have hm := momentFactor_pos a B m
  have hx : 0 ≤ common h a B m L D E := by unfold common; positivity
  have hy := compare_channel (D := D) (E := E) (L := L) hh hc
  refine (add_le_add (sum_scaled hh hd hr hk hx hy)
    (shift_scaled hh hd hr hk hx hy (compare_motion hh hs hd hc))).trans_eq ?_
  unfold constant common
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end

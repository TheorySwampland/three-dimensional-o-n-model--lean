module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Display

/-! Raise the Laurent radius by a factor a and divide the price of
each mark by a. An arm of length n+1 contains exactly n new marks,
so its operator gains just the constant factor a. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network.Flow Network.Flow.Slot
open Filter
open scoped Topology

variable {κ : Type} {F : Frame κ} {u γ a : ℝ} {η : Wide}

def atom (a : ℝ) (η : Wide) (x : Local F u) : Mass F u :=
  (a⁻¹)^count x.val.2 • point η x

theorem atom_norm (ha : 0 < a) (η : Wide) (x : Local F u) :
    ‖atom a η x‖ ≤ (a⁻¹)^count x.val.2 * price F η.val x.val := by
  rw [atom,norm_smul_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (point_norm η x) (by positivity)

theorem atom_unmarked (a : ℝ) (η : Wide) (x : Local F u) (hx : count x.val.2 = 0) :
    atom a η x = point η x := by rw [atom,hx,pow_zero,one_smul]

variable (h : Room F u η γ)

theorem arm_count (n : ℕ) (x : Local F u) :
    count (armLabel h.fit h.upper h.lower n x).val.2 = n + count x.val.2 := by
  change count (arm F n x.val).2 = _
  rw [Slot.arm,count_join,count_ring]
  exact congrArg (n + ·) (count_scale _ _)

theorem advance_atom (ha : 0 < a) (n : ℕ) (x : Local F u) :
    (a • h.advance n) (atom a η x) =
      (a*γ)^(n+1) • atom a η (armLabel h.fit h.upper h.lower n x) := by
  rw [atom,atom,arm_count h,_root_.smul_apply,map_smul,h.advance_point,smul_smul,smul_smul,
    smul_smul,mul_pow,pow_add,pow_succ a]
  have he : a^n*(a⁻¹)^n = 1 := by rw [← mul_pow,mul_inv_cancel₀ ha.ne',one_pow]
  congr 1
  linear_combination -a * γ^(n+1) * (a⁻¹)^count x.val.2 * he

theorem positive_sum (a : ℝ) :
    HasSum (fun n : ℕ => Line.move ((n:ℤ)+1) (a • h.advance n)) (a • h.positive) := by
  simp only [map_smul]
  exact h.summable.hasSum.const_smul a

theorem positive_causal (a : ℝ) :
    Causal (a • h.positive) (fun n => a • h.advance n) :=
  Causal.of_sum (positive_sum h a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end

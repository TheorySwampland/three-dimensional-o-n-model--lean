module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Grade
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Separate the linear displacement from all higher powers of the single sampled parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick

open Finset
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Form extract weight weight_power)
open Word.Arm (Sampling)
open scoped Classical

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {D d i n N J k : ℕ}

def index (J i : ℕ) := 8*(i+1)+J

def degree (N J : ℕ) := (8+J)*N

def change (P : E → F) (W : F) (x ξ : E) (i J : ℕ) (t : ℝ) :=
  (t^8)^(i+1) • (P (x+t^J • ξ) - (P x + t^J • W))

theorem expand {P : E → F} (h : Form (i+1) P) (W : F) (x ξ : E) (J : ℕ) (t : ℝ) :
    change P W x ξ i J t =
      t^index J i • (slope (i+1) P x ξ - W) +
      ∑ j ∈ range (i+1+1) \ range 2, t^(8*(i+1)+J*j) •
        extract (i+1) j (fun a => P (x+a • ξ)) := by
  rw [change,second (Nat.succ_pos i) h x ξ (t^J)]
  rw [show P x + t^J • slope (i+1) P x ξ + (t^J)^2 • remainder (i+1) P x ξ (t^J) -
      (P x + t^J • W) =
      t^J • (slope (i+1) P x ξ - W) + (t^J)^2 • remainder (i+1) P x ξ (t^J) by
        rw [smul_sub]; abel]
  rw [smul_add,smul_smul,← pow_mul,← pow_add,index,remainder,smul_sum,smul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
  have h₂ := le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hj).2)
  rw [smul_smul,smul_smul,mul_assoc,← pow_add,Nat.add_sub_of_le h₂,← pow_mul,← pow_add]

theorem range_bound (hi : i < N) {j : ℕ} (hj : j ≤ i+1) (J : ℕ) :
    8*(i+1) + J*j ≤ degree N J := by
  unfold degree
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hi) (Nat.mul_le_mul_left _ (hj.trans hi))

theorem isolate {P : E → F} (h : Form (i+1) P) (W : F) (x ξ : E)
    (hi : i < N) (hJ : 8*(n+1) < J) (y : ℝ) :
    extract (degree N J) (index J n) (fun c => change P W x ξ i J (c*y)) =
      if i = n then y^index J i • (slope (i+1) P x ξ - W) else 0 := by
  simp_rw [expand h W x ξ J]
  rw [extract_add,extract_total]
  have h₀ : index J i ≤ degree N J := by
    simpa only [index,Nat.mul_one] using range_bound hi (Nat.succ_pos i) J
  rw [monomial h₀]
  have he : index J i = index J n ↔ i = n := by unfold index; omega
  simp only [he]
  refine add_eq_left.mpr (sum_eq_zero fun j hj => ?_)
  have h₁ := Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hj).1)
  have h₂ : 2 ≤ j := le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hj).2)
  have h₃ := Nat.mul_le_mul_left J h₂
  rw [monomial (range_bound hi h₁ J),ite_eq_right (by unfold index; omega)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick
end

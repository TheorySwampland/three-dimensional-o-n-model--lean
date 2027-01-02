module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Peak
import Mathlib.Tactic.Positivity

/-! Recover the physical level as an exact rung of the same frame, including both endpoints of the relay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset Network Critical
open Real (exp)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ}
    {K j k h i n : ℕ} {a δ P C : ℝ}
open Relay

def rung (F : Flow.Frame κ) (i n : ℕ) (q : Fin (n+1)) := i + (n-q.val)*F.long

@[simp] theorem last (F : Flow.Frame κ) (i n : ℕ) :
    rung F i n (Fin.last n) = i := by
  simp [rung]

@[simp] theorem zero (F : Flow.Frame κ) (i n : ℕ) :
    rung F i n 0 = i+n*F.long := by
  simp [rung]

theorem level_eq (F : Flow.Frame κ) (i j n : ℕ) (q : Fin (n+1)) :
    Layout.level F.ratio (Axis.scale F (i+n*F.long) j) q.val =
      Axis.scale F (rung F i n q) j := by
  have hq : q.val ≤ n := Nat.le_of_lt_succ q.isLt
  have h : rung F i n q + q.val * F.long = i+n*F.long := by
    rw [rung,add_assoc,← add_mul,Nat.sub_add_cancel hq]
  rw [← h,Axis.spread]

theorem scale_div (F : Flow.Frame κ) (i j : ℕ) :
    (Axis.scale F i j).val = F.period^j / F.period^i := by
  exact inv_div _ _

theorem earlier_scale (F : Flow.Frame κ) (i j : ℕ) :
    (Axis.scale F i (j+1)).val = F.period * (Axis.scale F i j).val := by
  rw [scale_div,scale_div,pow_succ,mul_comm _ F.period,mul_div_assoc]

theorem below_one (hi : j < i) : (Axis.scale F i j).val < 1 := by
  rw [scale_div,div_lt_one (pow_pos F.period_pos _)]
  exact pow_lt_pow_right₀ F.period_gt hi

theorem below_top (F : Flow.Frame κ) (i j : ℕ) :
    (Axis.scale F i j).val ≤ F.period^j := by
  rw [scale_div]
  exact div_le_self (pow_pos F.period_pos _).le (one_le_pow₀ F.period_gt.le)

theorem live_of_scale (hj : 1 ≤ j) (h : (j:ℝ)^K ≤ (Axis.scale F i j).val) :
    Live F K j i := by
  refine ⟨le_of_not_gt fun hi => ?_,h⟩
  exact (below_one hi).not_ge ((one_le_pow₀ (Nat.one_le_cast.mpr hj)).trans h)

theorem live_level (h : Live F K j (i+n*F.long)) (q : Fin (n+1)) :
    Live F K j (rung F i n q) := by
  refine ⟨(Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _).trans h.1,?_⟩
  rw [← level_eq]
  exact h.2.trans (le_mul_of_one_le_left (Axis.scale F (i+n*F.long) j).property.le
    (one_le_pow₀ (one_le_pow₀ F.period_gt.le)))

theorem parent (hj : 2 ≤ j)
    (h : F.period * (j:ℝ)^K ≤ (Axis.scale F i j).val) :
    Live F K (j-1) i := by
  have he : (Axis.scale F i j).val = F.period * (Axis.scale F i (j-1)).val := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using earlier_scale F i (j-1)
  rw [he] at h
  exact live_of_scale (by omega) ((pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (Nat.sub_le _ _)) _).trans (le_of_mul_le_mul_left h F.period_pos))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end

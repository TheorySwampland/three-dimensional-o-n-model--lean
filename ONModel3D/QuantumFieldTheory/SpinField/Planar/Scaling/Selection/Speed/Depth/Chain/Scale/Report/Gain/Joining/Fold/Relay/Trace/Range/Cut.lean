module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Cut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Choose the earliest scale with sixfold clearance. If the depth is saturated the last available period remains within a fixed factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Range

open Critical Filter Reference Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Fold.Lag.Axis (scale)
open Fold.Lag.Band (Cut scale_div live_of_scale covered)
open Relay.Layout (level)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {m K T N j C i n d : ℕ}

theorem outer (h : (d:ℝ) ≤ F.period*F.period^T) (hd : 6 ≤ (d:ℝ)) :
    ∃ i, 6*(scale F i T).val ≤ d ∧ (d:ℝ) ≤ 6*F.period*(scale F i T).val := by
  have he : ∃ i, 6*(scale F i T).val ≤ d := by
    refine ⟨T,?_⟩
    rwa [scale_div,div_self (pow_pos F.period_pos _).ne',mul_one]
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  cases hq : Nat.find he with
  | zero =>
    rw [scale_div,pow_zero,div_one, mul_assoc]
    exact h.trans (le_mul_of_one_le_left (mul_nonneg F.period_pos.le
      (pow_nonneg F.period_pos.le _)) (by norm_num))
  | succ i =>
    have hu := lt_of_not_ge (Nat.find_min he (show i < Nat.find he by omega))
    have he' : F.period*(scale F (i+1) T).val = (scale F i T).val := by
      rw [scale_div,scale_div,pow_succ]
      field_simp [F.period_pos.ne']
    rw [mul_assoc,he']
    exact hu.le

theorem select (K : ℕ) (hj : 1 ≤ T) (h : (d:ℝ) ≤ F.period*F.period^T) :
    (d:ℝ) ≤ 6*F.period*(T:ℝ)^K ∨
      ∃ i n, Cut F K T i n ∧ 6*(scale F i T).val ≤ d ∧
        (d:ℝ) ≤ 6*F.period*(scale F i T).val := by
  by_cases hd : (d:ℝ) ≤ 6*F.period*(T:ℝ)^K
  · exact .inl hd
  have hp : 1 ≤ F.period*(T:ℝ)^K :=
    one_le_mul_of_one_le_of_one_le F.period_gt.le (one_le_pow₀ (Nat.one_le_cast.mpr hj))
  obtain ⟨i,hi,hu⟩ := outer h (by linarith only [hp,hd])
  have hl : (T:ℝ)^K ≤ (scale F i T).val :=
    le_of_mul_le_mul_left ((le_of_not_ge hd).trans hu) (mul_pos (by norm_num) F.period_pos)
  obtain ⟨n,hn⟩ := covered hj (live_of_scale hj hl)
  exact .inr ⟨i,n,hn,hi,hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Range
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Support
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An exponential box covers every marked point, every reference, and both insertion cutoffs uniformly. The common scalar volume has an exponential upper bound on the same range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Filter Finset Network Reference Critical
open Meet (window PositiveScale)
open Actual.Ancestor.Shift.Scale (Bounded radius)
open Actual.Ancestor
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} (F : Flow.Frame κ) {l : Filter ℕ} {j : ℕ → ℕ}

theorem period_bounded (hj : Tendsto j l atTop) :
    Bounded l (cellScale j) (fun s => F.period ^ j s) := by
  have hp := Real.log_pos F.period_gt
  refine ⟨2 * log F.period,by positivity,?_⟩
  filter_upwards [hj.eventually_ge_atTop 2] with s hs
  refine ⟨(pow_pos F.period_pos _).le,?_⟩
  have h : (2:ℝ) ≤ j s := by exact_mod_cast hs
  rw [← Real.exp_log F.period_pos,← Real.exp_natCast_mul,Real.log_exp,cell_log,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h hp.le]

theorem cutoff_bounded (hj : Tendsto j l atTop) :
    Bounded l (cellScale j) (fun s => (((j s+1)^2:ℕ):ℝ)) := by
  refine ⟨4,by norm_num,?_⟩
  filter_upwards [hj.eventually_ge_atTop 2] with s hs
  have h : (2:ℝ) ≤ j s := by exact_mod_cast hs
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (j s)) 2).trans ?_
  rw [← Real.exp_natCast_mul,cell_log,Real.exp_le_exp]
  push_cast
  linarith only [h]

theorem mesh_upper (i j : ℕ) :
    (mesh F i j).val⁻¹ ≤ F.period^j := by
  rw [mesh,inv_div]
  exact div_le_self (pow_pos F.period_pos _).le (one_le_pow₀ F.period_gt.le)

theorem volume_upper (i j : ℕ) :
    |volume F i j| ≤ (F.period^j)^3 := by
  rw [volume,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (mesh F i j).property.le) _)]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (mesh F i j).property.le) (mesh_upper F i j) _

theorem covers (hj : Tendsto j l atTop) (D : ℕ) :
    ∃ b : ℕ, ∀ᶠ s in l, ∀ i : ℕ, 4*i ≤ j s →
      let n := radius (cellScale j) b s
      (j s+1)^2 ≤ n ∧ n ≤ ⌈exp ((b:ℝ)*j s)⌉₊ ∧ D ≤ distance F i (j s) ∧
      distance F i (j s) ≤ n ∧
      ∀ k, sites (j s+1) (marks F i (j s) k) ⊆ box n := by
  have ha := cell_positive hj
  have h := Shift.Scale.constant ha (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (span_pos F).le)
  have he := (Shift.Scale.constant ha zero_le_one).add (h.mul (period_bounded F hj)) ha
  obtain ⟨u,hu,hh⟩ := he.add (cutoff_bounded hj) ha
  let b := ⌈u⌉₊
  refine ⟨b,?_⟩
  filter_upwards [ha.large,hh,hj.eventually (distance_top F D)] with s hs hd ht i hi
  intro n
  have h₀ : 1 + 9*span F*F.period^j s + (((j s+1)^2:ℕ):ℝ) ≤ exp ((b:ℝ)*window (cellScale j) s) :=
    hd.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (zero_le_one.trans hs)))
  have hp := span_pos F
  have hq := F.period_pos
  have h₁ : (j s+1)^2 ≤ n :=
    Nat.cast_le.mp ((le_add_of_nonneg_left (by positivity)).trans (h₀.trans (Nat.le_ceil _)))
  have h₂ : Signal.limit (mesh F i (j s)) (span F) ≤ n := by
    apply Nat.ceil_mono
    rw [add_div,div_self (mesh F i (j s)).property.ne',div_eq_mul_inv]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mesh_upper F i _) (by positivity))).trans
      ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans h₀)
  refine ⟨h₁,Nat.ceil_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by rw [cell_log]; exact sub_le_self _ zero_le_one) (Nat.cast_nonneg b))),ht i hi,
    (distance_le F i _).trans h₂,fun k => union_subset (Critical.Cut.box_subset h₁) ?_⟩
  intro z hz
  obtain ⟨d,_,rfl⟩ := mem_image.mp hz
  exact Critical.Cut.box_subset h₂ (support_marks F i _ k d).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end

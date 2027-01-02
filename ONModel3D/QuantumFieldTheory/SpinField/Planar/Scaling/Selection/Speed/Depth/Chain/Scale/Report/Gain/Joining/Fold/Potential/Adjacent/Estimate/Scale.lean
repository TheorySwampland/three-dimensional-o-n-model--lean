module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the rapid sampling scale simultaneously inside the two moving windows and both Gaussian insertion radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate

open Filter Asymptotics
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Meet (PositiveScale window)
open Actual.Ancestor.Shift.Scale (Rapid)
open Real (exp)
open scoped Topology

variable {l : Filter ℕ} {α y : ℕ → ℝ} {U V : ℕ → ℕ} {d : ℝ} {n : ℕ}

def lower (α : ℕ → ℝ) (s : ℕ) := ⌈window α s^2⌉₊

theorem sublinear (ha : PositiveScale l α) :
    window α =o[l] fun s => (lower α s:ℝ) := by
  refine isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [ha.large,ha.window_top.eventually_ge_atTop (1/c)] with s hs hu
  have hp := zero_le_one.trans hs
  rw [Real.norm_of_nonneg hp,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil (window α s^2)) hc.le)
  rw [sq,← mul_assoc]
  exact le_mul_of_one_le_left hp (by rw [mul_comm]; exact (div_le_iff₀ hc).mp hu)

theorem scale (ha : PositiveScale l α)
    (hU : window α =o[l] fun s => (U s:ℝ)) (hV : window α =o[l] fun s => (V s:ℝ)) :
    ∃ y, PositiveScale l y ∧ Rapid l α y ∧
      (window y =o[l] fun s => (U s:ℝ)) ∧ (window y =o[l] fun s => (V s:ℝ)) ∧
      (window y =o[l] fun s => (lower α s:ℝ)) := by
  have he : window α =o[l] fun s => ((min (U s) (V s):ℕ):ℝ) := by
    refine isLittleO_iff.mpr fun c hc => ?_
    filter_upwards [hU.bound hc,hV.bound hc] with s hu hv
    rcases le_total (U s) (V s) with h|h
    · simpa only [min_eq_left h] using hu
    simpa only [min_eq_right h] using hv
  obtain ⟨y,hy,hp,h,h'⟩ := Overlap.Interpolation.scale (U := fun s => min (U s) (V s)) ha he (sublinear ha)
  refine ⟨y,hy,hp,h.trans_isBigO (IsBigO.of_norm_eventuallyLE (.of_forall fun s => ?_)),
    h.trans_isBigO (IsBigO.of_norm_eventuallyLE (.of_forall fun s => ?_)),h'⟩
  · simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (min_le_left ..)
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (min_le_right ..)

theorem cut (hy : PositiveScale l y) (hr : window y =o[l] fun s => (lower α s:ℝ))
    (hd : 0 < d) (K : ℕ) :
    ∀ᶠ s in l, ∀ u : ℕ, window α s^2 ≤ (u:ℝ) →
      2*Source.factor d*exp (-(d/2*u)) ≤ y s^K := by
  have hc := half_pos hd
  filter_upwards [Residual.subsidy hy hr hc (K+1),
    Residual.absorb_nat hy (Nat.lt_succ_self K) (2*Source.factor d)] with s he ha u hu
  have h : lower α s ≤ u := Nat.ceil_le.mpr hu
  have hf : 0 < 2*Source.factor d := mul_pos two_pos (Source.factor_pos hd)
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ he) hf.le).trans ha
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hc.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate
end

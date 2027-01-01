module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Radius
import Mathlib.Tactic.Linarith

/-! Insert a logarithmic scale strictly between the observation width and
both remaining physical times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation

open Filter Asymptotics Real
open Meet (PositiveScale window)
open Ancestor.Shift.Scale (Rapid)
open scoped Topology

variable {l : Filter ℕ} {a y : ℕ → ℝ} {U V : ℕ → ℕ}

theorem scale (ha : PositiveScale l a)
    (hu : window a =o[l] fun s => (U s:ℝ)) (hv : window a =o[l] fun s => (V s:ℝ)) :
    ∃ y, PositiveScale l y ∧ Rapid l a y ∧
      (window y =o[l] fun s => (U s:ℝ)) ∧ (window y =o[l] fun s => (V s:ℝ)) := by
  let R := fun s => ((min (U s) (V s):ℕ):ℝ)
  have hr : window a =o[l] R := by
    refine isLittleO_iff.mpr fun c hc => ?_
    filter_upwards [hu.bound hc,hv.bound hc] with s hs ht
    unfold R
    rcases le_total (U s) (V s) with h|h
    · simpa only [min_eq_left h] using hs
    simpa only [min_eq_right h] using ht
  let L := fun s => √(R s * window a s)
  obtain ⟨h₁,h₂⟩ := Meet.Weight.intermediate hr
    (ha.large.mono fun _ h => zero_le_one.trans h)
    (.of_forall fun _ => Nat.cast_nonneg _)
  let y := fun s => exp (1-L s)
  have he : window y = L := by
    funext s
    rw [window,show y s = exp (1-L s) from rfl,Real.log_exp,sub_sub_cancel]
  have hp : Rapid l a y := by
    intro d hd
    filter_upwards [(h₁.const_mul_left (d+1)).bound one_pos,ha.large] with s hs h
    rw [one_mul,Real.norm_of_nonneg (sqrt_nonneg _)] at hs
    have hh : (d+1)*window a s ≤ L s := (le_abs_self _).trans hs
    exact ⟨(exp_pos _).le,exp_le_exp.mpr (by linarith only [hh,h])⟩
  refine ⟨y,⟨.of_forall fun _ => exp_pos _,?_⟩,hp,?_,?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha.zero
      (.of_forall fun _ => (exp_pos _).le) ?_
    filter_upwards [hp 1 zero_le_one,ha.pos] with s hs ht
    refine hs.2.trans (le_trans (exp_le_exp.mpr ?_) (exp_log ht).le)
    unfold window
    linarith only
  · rw [he]
    refine h₂.trans_isBigO (IsBigO.of_norm_eventuallyLE (.of_forall fun s => ?_))
    dsimp only [R]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (min_le_left _ _)
  rw [he]
  refine h₂.trans_isBigO (IsBigO.of_norm_eventuallyLE (.of_forall fun s => ?_))
  dsimp only [R]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (min_le_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation
end

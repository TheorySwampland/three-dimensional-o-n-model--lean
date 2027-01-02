module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Fits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical clearance may lie on either side of the unit scale. Keep the sign of its selected period and bound the absolute value independently of the observation depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open Network Filter
open Network.Flow (Frame Family)
open Real (log exp)
open QFTInfra.Foundation (Point)
open Meet (PositiveScale depth window)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {A K W C : ℝ} {v : ℤ} {j : ℕ}

theorem phase_bound (F : Frame κ) (m : ℕ) (A C : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ W ≥ (1:ℝ), ∀ R ≤ C*W, ∀ n : ℕ, (n:ℝ) ≤ C*W →
      ∀ q : ℝ, |log q| ≤ A + R + n*log F.ratio.val →
        |((F.octave q - (m:ℤ) : ℤ) : ℝ)| ≤ K*W := by
  let D := |A| + C + C*log F.ratio.val + ((m:ℝ)+1)*log F.period
  have hp := Real.log_pos F.period_gt
  have hr := Real.log_nonneg F.ratio_ge
  refine ⟨max 1 (D/log F.period),le_max_left ..,fun W hW R hR n hn q hq => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hW))
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  refine (Time.octave_cost F m q).trans ?_
  have hA := (le_abs_self A).trans (le_mul_of_one_le_right (abs_nonneg _) hW)
  have hm : 0 ≤ ((m:ℝ)+1)*log F.period := by positivity
  unfold D
  linarith only [hq,hA,hR,mul_le_mul_of_nonneg_right hn hr,le_mul_of_one_le_right hm hW]

theorem phase_box (F : Frame κ) (m : ℕ) (hC : 0 ≤ C) :
    ∃ K ≥ (1:ℝ), ∀ W ≥ (1:ℝ), ∀ R ≤ C*W, ∀ z y : Point 2, ∀ I : Family,
      Time.Boxed R z I → QFTInfra.Foundation.radius (y-z) ≤ exp (C*W) →
        |((F.octave (Flow.clearance I y) - (m:ℤ) : ℤ) : ℝ)| ≤ K*W := by
  obtain ⟨K,hK,h⟩ := phase_bound F m (log 2) C
  refine ⟨K,hK,fun W hW R hR z y I hi hy => ?_⟩
  have hW' := mul_nonneg hC (zero_le_one.trans hW)
  refine h W hW (C*W) le_rfl 0 (by simpa using hW') _ ?_
  simpa using (hi.mono hR).distance hW' hy

theorem period_eq (F : Frame κ) (v : ℤ) : F.period^v = exp ((v:ℝ)*log F.period) := by
  rw [← Real.log_zpow,Real.exp_log (zpow_pos F.period_pos _)]

theorem phase_range (F : Frame κ) (h : |(v:ℝ)| ≤ K*W) :
    exp (-(K*log F.period)*W) ≤ F.period^v ∧ F.period^v ≤ exp (K*log F.period*W) := by
  have hp := Real.log_pos F.period_gt
  rw [period_eq,Real.exp_le_exp,Real.exp_le_exp]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right (abs_le.mp h).1 hp.le],
    by linarith only [mul_le_mul_of_nonneg_right (abs_le.mp h).2 hp.le]⟩

theorem resolution (F : Frame κ) (hw : PositiveScale l w) (K : ℝ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l, let j := depth w D s
      ∀ v : ℤ, |(v:ℝ)| ≤ K*window w s →
        2*(F.period^j)⁻¹ ≤ F.period^v ∧
        exp (-(K*log F.period)*window w s) ≤ F.period^v ∧
        F.period^v ≤ exp (K*log F.period*window w s) ∧
        exp (log F.period/2*j) ≤ F.period^(v+(j:ℤ)) := by
  have hp := Real.log_pos F.period_gt
  have ht : Tendsto (fun j : ℕ => exp (log F.period/2*j)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hp))
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*K)]
    with D hD hK
  filter_upwards [hw.large,(Whitney.Read.depth_top hw hD).eventually (ht.eventually_ge_atTop 2)] with s hs hj
  intro j v hv
  obtain ⟨h₁,h₂⟩ := phase_range F hv
  have h₃ : exp (log F.period/2*j) ≤ F.period^(v+(j:ℤ)) := by
    rw [period_eq,Int.cast_add,Int.cast_natCast,Real.exp_le_exp]
    have he : 2*K*window w s ≤ (j:ℝ) :=
      (mul_le_mul_of_nonneg_right hK (zero_le_one.trans hs)).trans (Meet.lower_depth w D s)
    linarith only [mul_le_mul_of_nonneg_right he hp.le,
      mul_le_mul_of_nonneg_right (abs_le.mp hv).1 hp.le]
  refine ⟨?_,h₁,h₂,h₃⟩
  rw [← div_eq_mul_inv,div_le_iff₀ (pow_pos F.period_pos _),← zpow_natCast,
    ← zpow_add₀ F.period_pos.ne']
  exact hj.trans h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end

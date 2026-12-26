module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Mean

/-! Conditional slope estimates on a finite angular graph, centerstep/slope.md
and centerstep/heat.md (3). The scalar estimates are uniform in the exterior
table and in the amplitude of the shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open Set Real
open Split (Box plus base)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J : E → ℝ} {D : ℝ} {d w : V → ℝ} {K : ℕ} {ℓ : ℝ}
  (h : Network u v J D) (hd : Box d) (t : E → ℝ) (hw : w ∈ Icc 0 d) (i : V)

include h hd hw

theorem good_bounds (hk : D ^ 2 / 2 ≤ K) :
    0 ≤ good u v J t w i K ∧ good u v J t w i K ≤ gain u v J t w i := by
  let S := Slice.mk u v J D d i h hd
  have hr : w i / d i ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hw.1 i) (hd.pos i).le, (div_le_one (hd.pos i)).mpr (hw.2 i)⟩
  have ht := S.keep t hw hk hr
  simpa only [S, line, mul_div_cancel₀ _ (hd.pos i).ne', Function.update_eq_self] using ht

/-- Retaining the low-degree positive contribution gives every moment below two. -/
theorem good_moment (hk : D ^ 2 / 2 ≤ K) (hl : 1 < ℓ) (hu : ℓ < 2) :
    look d (plus u v J t d) w i (fun x => good u v J t x i K ^ ℓ) ≤
      (2 * ceiling D / (2-ℓ)) *
        level D K (mean d (plus u v J t d) w i) (mean d (base u v J d) w i)
          (high u v J t d w i K) / d i ^ ℓ := by
  let S := Slice.mk u v J D d i h hd
  exact (S.shifted_ratio t hw).moment (S.shifted_cut t hw hk) (S.shifted_approx t hw K) hl hu
    (hd.pos i) ((continuous_good h t i K).comp (line_cont d w i)).continuousOn
    (fun r _ => S.rateLow_eq t hw K r)

/-- The removed part only costs the conditional visit tail. -/
theorem bad_moment (hk : D ^ 2 / 2 ≤ K) :
    look d (plus u v J t d) w i (fun x => gain u v J t x i - good u v J t x i K) ≤
      ceiling D ^ 2 * high u v J t d w i K / d i := by
  let S := Slice.mk u v J D d i h hd
  rw [sq, mul_assoc]
  exact (S.shifted_ratio t hw).discarded (S.shifted_cut t hw hk) (hd.pos i)
    ((continuous_gain h t i).comp (line_cont d w i)).continuousOn
    ((continuous_good h t i K).comp (line_cont d w i)).continuousOn
    (fun r _ => S.rateLow_eq t hw K r) (fun r _ => S.rateShift_eq t w r)

/-- At small radii no truncation is required. Only positive visit counts
contribute to this first-moment estimate. -/
theorem gain_moment :
    look d (plus u v J t d) w i (fun x => gain u v J t x i) ≤
      ceiling D ^ 2 * look d (plus u v J t d) w i (fun x => Angular.visits u v J t x i) / d i := by
  let S := Slice.mk u v J D d i h hd
  have hb := (S.shifted_ratio t hw).full_cost (S.shifted_whole t hw) (hd.pos i)
    ((continuous_gain h t i).comp (line_cont d w i)).continuousOn (fun r _ => S.rateShift_eq t w r)
  rw [sq, mul_assoc]
  exact hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (S.full_increase t hw) (zero_le_one.trans (one_le_ceiling _))) (hd.pos i).le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end

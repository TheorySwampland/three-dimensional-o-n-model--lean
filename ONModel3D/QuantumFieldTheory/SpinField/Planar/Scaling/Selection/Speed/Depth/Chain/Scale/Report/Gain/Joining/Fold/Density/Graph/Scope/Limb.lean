module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Range

/-! A limb may be read at its true physical center or after a
signed rescaling and translation. In either case the resulting
label satisfies the same common window estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent

open Network Network.Flow Real
open Network.Flow.Room (armCost capSize)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {B W : ℝ} {a : ℤ} {x : Point 2}
    {t t₀ : F.Tone} {q : Sphere} {n : ℕ}

theorem limb (hf : Fit F) (b : Fin F.ends.count) (hB : 0 ≤ B) (hW : 1 ≤ W)
    (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos
      (Flow.arm F.ratio F.ends.unit (F.ends.inner b) q n))
    (hn : (n:ℝ) ≤ B*W) (hl : exp (-(B*W)) ≤ F.period^a * q.2.val)
    (hu : F.period^a * q.2.val ≤ exp (B*W))
    (hx : radius (x + F.period^a • q.1 - Limb.origin t₀) ≤ exp (B*W)) :
    Measure.Scope t₀ t x a (Flow.arm F.ratio F.ends.unit (F.ends.inner b) q n)
      (bound F (armRate F B)*W) := by
  let v := Flow.arm F.ratio F.ends.unit (F.ends.inner b) q n
  have hv : v.1 ≠ 0 := by
    have h := Flow.label_nonempty t.val
    rw [ht] at h
    exact h
  let i : Fin v.1 := ⟨0,Nat.pos_of_ne_zero hv⟩
  obtain ⟨h₁,h₂,h₃⟩ := arm_items hf b q n i
  have h₄ : rateHigh F B ≤ armRate F B := le_max_left _ _
  have h₅ : rateLow F B ≤ armRate F B := (le_max_left _ _).trans (le_max_right _ _)
  have h₆ : B+log 5 ≤ armRate F B := (le_max_right _ _).trans (le_max_right _ _)
  have hw := zero_le_one.trans hW
  have hc := (ceiling (B := B) hW).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₆ hw))
  have hp := (zpow_pos F.period_pos a).le
  have h₀ : 0 ≤ rateHigh F B := by unfold rateHigh; positivity
  refine witness (h₀.trans h₄) hW ht ?_ i ?_ ?_ ?_
  · refine (arm_cost hf b q n).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h₄ hw))
    unfold rateHigh
    linarith only [hn,le_abs_self (armCost F (capSize F)),
      le_mul_of_one_le_right (abs_nonneg (armCost F (capSize F))) hW,hW]
  · exact (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h₅ hw))).trans
      ((floor F hW hn hl).trans (mul_le_mul_of_nonneg_left h₁ hp))
  · exact (mul_le_mul_of_nonneg_left h₂ hp).trans
      (by linarith only [hu,hc,exp_pos (B*W)])
  refine (Flow.Room.triangle _ (x + F.period^a • q.1) _).trans ?_
  rw [add_sub_add_left_eq_sub,← smul_sub,Stress.Geometry.radius_smul hp]
  linarith only [mul_le_mul_of_nonneg_left h₃ hp,hx,hc,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent
end

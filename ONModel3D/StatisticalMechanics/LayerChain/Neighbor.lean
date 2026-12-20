module

public import ONModel3D.StatisticalMechanics.LayerChain.Transition

/-! Conditional expectations of the rows immediately after and before
the observed row in center-plane/short.md, lines 26–30. The forward
and backward densities need not be identified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain.Stack

open MeasureTheory

variable {N : ℕ+} (D : Stack N)

def after (H : C(D.Row, ℝ)) : C(D.Row, ℝ) :=
  D.advance (H.comp ⟨Prod.snd, continuous_snd⟩)

def before (F : C(D.Row, ℝ)) : C(D.Row, ℝ) :=
  ⟨fun y => ∫ x, F x * (D.joint (x, y) / D.marginal y) ∂reference N D.B, by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := reference N D.B)
        (f := fun y x => F x * (D.joint (x, y) / D.marginal y))
        ((F.continuous.comp continuous_snd).mul
          ((D.joint.continuous.comp continuous_swap).div
            (D.marginal.continuous.comp continuous_fst) fun p => (D.marginal_pos p.1).ne'))
        isCompact_univ⟩

theorem after_apply (H : C(D.Row, ℝ)) (x : D.Row) :
    D.after H x = ∫ y, H y * D.transition (x, y) ∂reference N D.B := rfl

theorem before_apply (F : C(D.Row, ℝ)) (y : D.Row) :
    D.before F y = ∫ x, F x * (D.joint (x, y) / D.marginal y) ∂reference N D.B := rfl

theorem after_mul (H : C(D.Row, ℝ)) (x : D.Row) :
    D.after H x * D.marginal x = ∫ y, H y * D.joint (x, y) ∂reference N D.B :=
  D.advance_mul (H.comp ⟨Prod.snd, continuous_snd⟩) x

theorem before_mul (F : C(D.Row, ℝ)) (y : D.Row) :
    D.before F y * D.marginal y = ∫ x, F x * D.joint (x, y) ∂reference N D.B := by
  rw [before_apply, ← integral_mul_const]
  simp only [mul_assoc, div_mul_cancel₀ _ (D.marginal_pos y).ne']

theorem after_one : D.after 1 = 1 := by
  ext x
  apply mul_right_cancel₀ (D.marginal_pos x).ne'
  simp only [after_mul, ContinuousMap.one_apply, one_mul, joint_right]

theorem before_one : D.before 1 = 1 := by
  ext y
  apply mul_right_cancel₀ (D.marginal_pos y).ne'
  simp only [before_mul, ContinuousMap.one_apply, one_mul, joint_left]

theorem integral_after (i : ℕ) (H G : C(D.Row, ℝ)) :
    (∫ σ, H (D.row (i + 1) σ) * G (D.row i σ) ∂D.μ.toMeasure) =
      ∫ σ, D.after H (D.row i σ) * G (D.row i σ) ∂D.μ.toMeasure := by
  let T : C(D.Row × D.Row, ℝ) :=
    ⟨fun p => H p.2 * G p.1, (H.continuous.comp continuous_snd).mul
      (G.continuous.comp continuous_fst)⟩
  refine (D.integral_rows i T).trans (Eq.trans ?_ (D.integral_row i (D.after H * G)).symm)
  apply integral_congr_ae
  filter_upwards with x
  change (∫ y, H y * G x * D.joint (x, y) ∂reference N D.B) =
    D.after H x * G x * D.marginal x
  simp_rw [mul_right_comm _ (G x), integral_mul_const, after_mul]

theorem integral_before (i : ℕ) (F G : C(D.Row, ℝ)) :
    (∫ σ, F (D.row i σ) * G (D.row (i + 1) σ) ∂D.μ.toMeasure) =
      ∫ σ, D.before F (D.row (i + 1) σ) * G (D.row (i + 1) σ) ∂D.μ.toMeasure := by
  let T : C(D.Row × D.Row, ℝ) :=
    ⟨fun p => F p.1 * G p.2, (F.continuous.comp continuous_fst).mul
      (G.continuous.comp continuous_snd)⟩
  refine (D.integral_rows i T).trans (Eq.trans ?_ (D.integral_row (i + 1) (D.before F * G)).symm)
  rw [integral_integral_swap (f := fun x y => T (x, y) * D.joint (x, y))
    ((T.continuous.mul D.joint.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with y
  change (∫ x, F x * G y * D.joint (x, y) ∂reference N D.B) =
    D.before F y * G y * D.marginal y
  simp_rw [mul_right_comm _ (G y), integral_mul_const, before_mul]

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain.Stack
end
end

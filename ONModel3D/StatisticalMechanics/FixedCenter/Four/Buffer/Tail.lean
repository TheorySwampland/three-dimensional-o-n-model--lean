module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Projection
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside.Gaussian
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Maximum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The center and the whole trajectory of one arm have Gaussian tails.
The path estimate uses two real maxima, hence no factor from the grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer

open MeasureTheory Window

variable {m : ℕ} {β Δ b L : ℝ}

theorem center_tail (m : ℕ) (Δ : ℝ) (hβ : 0 < β) (hL : 0 ≤ L) (l : Bool) :
    (law β m Δ).real {x | L ≤ ‖x.1 l‖} ≤ 2 * Real.exp (-(Outside.decay β)*L^2) := by
  rcases hL.eq_or_lt with h | h
  · exact measureReal_le_one.trans (by norm_num [← h])
  have hm : MeasurableSet {z : ℂ | L ≤ ‖z‖} := measurableSet_le measurable_const measurable_norm
  refine ((center_preserving β m Δ l).measureReal_preimage hm.nullMeasurableSet).le.trans ?_
  refine (measureReal_mono ?_).trans (Outside.center_tail hβ hL)
  exact fun z hz => lt_of_lt_of_le (by linarith : L/4 < L) hz

private theorem real_tail (β : ℝ) (hΔ : 0 < Δ) (hb : 0 < b) (hm : (m:ℝ)*Δ ≤ b)
    (hL : 0 < L) (k : Fin 2) :
    (Mesh.law m (Fin 2) Δ).real {W | L * √b / 2 ≤ Mesh.maximum W k} ≤
      2 * Real.exp (-(Outside.decay β)*L^2) := by
  refine (Mesh.maximum_le m k hΔ hb hm (by positivity : 0 < L * √b / 2)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  rw [neg_mul, div_pow, mul_pow, Real.sq_sqrt hb.le]
  refine neg_le_neg ((mul_le_mul_of_nonneg_right (show Outside.decay β ≤ 1/8 from
    (min_le_right _ _).trans (by norm_num)) (sq_nonneg L)).trans_eq ?_)
  field_simp
  ring

private theorem position_le (Δ : ℝ) (W : Mesh.Sample m (Fin 2)) (j : Fin m) :
    ‖Polar.position Δ 0 W j - 1‖ ≤ Mesh.maximum W 0 + Mesh.maximum W 1 := by
  rw [Polar.position, mul_zero, add_zero, add_sub_cancel_left]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (Mesh.abs_X_le W 0 j.isLt) (Mesh.abs_X_le W 1 j.isLt))

theorem leaf_tail (β : ℝ) (hΔ : 0 < Δ) (hb : 0 < b) (hm : (m:ℝ)*Δ ≤ b)
    (hL : 0 ≤ L) (i : Arm) :
    (law β m Δ).real {x | ∃ j, L * √b ≤ ‖x.2 i j - 1‖} ≤
      4 * Real.exp (-(Outside.decay β)*L^2) := by
  rcases hL.eq_or_lt with h | h
  · exact measureReal_le_one.trans (by norm_num [← h])
  let S := {z : Fin m → ℂ | ∃ j, L * √b ≤ ‖z j - 1‖}
  have hs : MeasurableSet S := by
    simp only [S, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_le measurable_const
      (((measurable_pi_apply j).sub_const 1).norm)
  let A (k : Fin 2) := {W : Mesh.Sample m (Fin 2) | L * √b / 2 ≤ Mesh.maximum W k}
  have hu : Polar.position Δ 0 ⁻¹' S ⊆ A 0 ∪ A 1 := by
    rintro W ⟨j,hj⟩
    have hx := hj.trans (position_le Δ W j)
    by_cases h₀ : L * √b / 2 ≤ Mesh.maximum W 0
    · exact Or.inl h₀
    exact Or.inr (show L * √b / 2 ≤ Mesh.maximum W 1 by linarith)
  refine ((arm_preserving β m Δ i).measureReal_preimage hs.nullMeasurableSet).le.trans ?_
  rw [← (Polar.position_preserving m Δ 0).measureReal_preimage hs.nullMeasurableSet]
  refine (measureReal_mono hu).trans ((measureReal_union_le (A 0) (A 1)).trans ?_)
  exact (add_le_add (real_tail β hΔ hb hm h 0) (real_tail β hΔ hb hm h 1)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer
end

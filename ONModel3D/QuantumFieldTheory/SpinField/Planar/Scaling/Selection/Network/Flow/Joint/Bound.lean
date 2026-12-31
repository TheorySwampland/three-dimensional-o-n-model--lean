module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Locate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One geometric bound suffices for every pair of widths when
the two readouts are treated as a single linear argument. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint

open Chart (Majorant)

variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {x : X} {f : X → Y →L[ℝ] Z}

theorem uniform (hf : AnalyticAt ℝ f x) {r : ℝ} (hr : 0 ≤ r) :
    ∃ ρ > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ (o : W) (L : W →L[ℝ] X), ‖L‖ ≤ 1 →
      ∀ d > (0:ℝ), ∀ e : Y, ‖e‖ ≤ r/d →
        Majorant (fun u => f (x + L (u-o)) e) o ρ (K/d) ∧ ‖f x e‖ ≤ K/d := by
  obtain ⟨ρ,hρ,C,h⟩ := exists_majorant hf
  let A := max ‖f x‖ C
  have ha : 0 ≤ A := (norm_nonneg _).trans (le_max_left _ _)
  refine ⟨ρ,hρ,r*A,mul_nonneg hr ha,?_⟩
  intro o L hL d hd e he
  have h₀ : ‖ContinuousLinearMap.apply ℝ Z e‖ ≤ r/d :=
    ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hr hd.le) fun p =>
      (p.le_opNorm e).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have h₁ : ‖ContinuousLinearMap.apply ℝ Z e‖ * A ≤ r*A/d :=
    (mul_le_mul_of_nonneg_right h₀ ha).trans_eq (div_mul_eq_mul_div _ _ _)
  have hh := majorant_affine (majorant_mono h (le_max_right ‖f x‖ C)) hρ L hL (x₀ := o)
  refine ⟨majorant_mono (majorant_map hh hρ (ContinuousLinearMap.apply ℝ Z e)) h₁,?_⟩
  exact ((ContinuousLinearMap.apply ℝ Z e).le_opNorm (f x)).trans
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)).trans h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Coordinate
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Laplace

/-! Domination of the edge differences of the coordinates and of the readings of the
pendants, section 2 of research/critical-state/work/moderate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace

variable {N : ℕ+} {a b : Fin N} {β : ℝ}

theorem dominated_mono {F : Spin N → ℝ} {C C' : ℝ} (h : Dominated β F C) (hC : C ≤ C') :
    Dominated β F C' := by
  intro k w hw g
  refine (h k w hw g).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _ => sq_nonneg _))) ?_)
  exact integral_nonneg fun σ => mul_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg fun x _ => (hw _).le)

theorem dominated_density (hβ : 0 < β) (hab : a ≠ b) (z : Disc a b) :
    Dominated β (density hab z) (17 * mixtureScale β) := by
  have hc : Continuous fun x : Circle => (joinSpin hab (z, x)).val :=
    continuous_subtypeVal.comp ((continuous_joinSpin hab).comp (Continuous.prodMk_right z))
  exact dominated_laplace (ρ := XY.uniform) (T := fun x : Circle => (joinSpin hab (z, x)).val)
    (fun x => (by simp : ‖(joinSpin hab (z, x)).val‖ = 1).le) hβ hc.measurable

/-- The edge differences of every coordinate and of every reading are dominated by a
Gaussian, with one constant for all tables, volumes and one-site weights. -/
theorem domination (hβ : 0 < β) (hab : a ≠ b) : Moderate.Domination hab β := by
  have h1 : 0 < 1 / (2 * β) := by positivity
  have h2 : 0 < 17 * mixtureScale β := mul_pos (by norm_num) (Real.exp_pos _)
  exact ⟨1 / (2 * β) + 17 * mixtureScale β, add_pos h1 h2,
    fun c => dominated_mono (dominated_coordinate c hβ) (by linarith),
    fun z => dominated_mono (dominated_density hβ hab z) (by linarith)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end

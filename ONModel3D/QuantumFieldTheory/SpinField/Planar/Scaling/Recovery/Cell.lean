module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Test the reflected residual against an arbitrary predictor on a
finite magnetic record. Only its L¹ error against the conditional
expectation on the physical spins enters the estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Cell

open Critical Scaling MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
local notation "Ω" => SpinConfiguration 2

variable (ν : ProbabilityMeasure Ω) (b : ℕ → Cut) (j : ℕ)
    {F : Ω → Field 2} {X Y Z : Ω → ℝ}

/-- A reading with the same pairing against the residual can replace
the original one. No bound on the predictor is needed. -/
theorem dual (hF : Measurable F) (hX : Measurable X)
    (hx : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) (hZ : Integrable Z ν.toMeasure)
    (he : (∫ σ, Y σ * residual ν b j F X σ ∂ν.toMeasure) =
      ∫ σ, Z σ * residual ν b j F X σ ∂ν.toMeasure) (g : Row j → ℝ) :
    |∫ σ, Y σ * residual ν b j F X σ ∂ν.toMeasure| ≤
      ∫ σ, |Z σ - g (read b j (F σ))| ∂ν.toMeasure := by
  let y := residual ν b j F X
  let V := fun σ => g (read b j (F σ))
  have hV : Integrable V ν.toMeasure := integrable_row ν b j hF g
  have h₀ : (∫ σ, V σ * y σ ∂ν.toMeasure) = 0 := by
    simpa only [V,y,mul_comm] using integral_mul ν b j hF hX hx g
  have hy : Measurable y := measurable_residual ν b j hF hX
  have hb : ∀ᵐ σ ∂ν.toMeasure, ‖y σ‖ ≤ 1 :=
    Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le (abs_residual ν b j F hx σ)
  have h : (∫ σ, Y σ * y σ ∂ν.toMeasure) =
      ∫ σ, (Z σ - V σ) * y σ ∂ν.toMeasure := by
    simp_rw [sub_mul]
    rw [integral_sub (hZ.mul_bdd hy.aestronglyMeasurable hb)
      (hV.mul_bdd hy.aestronglyMeasurable hb),h₀,sub_zero]
    exact he
  rw [h,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hZ.sub hV).abs (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_residual ν b j F hx σ)

theorem error (hF : Measurable F) (hX : Measurable X)
    (hx : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) (hZ : Integrable Z ν.toMeasure)
    (he : ∀ u : Row j → ℝ,
      (∫ σ, reflected (residual ν b j F X) σ * u (read b j (F σ)) ∂ν.toMeasure) =
        ∫ σ, Z σ * u (read b j (F σ)) ∂ν.toMeasure)
    (hp : (∫ σ, reflected (residual ν b j F X) σ * X σ ∂ν.toMeasure) =
      ∫ σ, Z σ * X σ ∂ν.toMeasure) (g : Row j → ℝ) :
    |∫ σ, reflected (residual ν b j F X) σ * residual ν b j F X σ ∂ν.toMeasure| ≤
      ∫ σ, |Z σ - g (read b j (F σ))| ∂ν.toMeasure := by
  refine dual ν b j hF hX hx hZ ?_ g
  let m := mean ν b j F X
  have h₁ : ∀ᵐ σ ∂ν.toMeasure, ‖X σ‖ ≤ 1 := Eventually.of_forall fun σ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hx σ).1]
    exact (hx σ).2
  have h₂ : ∀ᵐ σ ∂ν.toMeasure, ‖m (read b j (F σ))‖ ≤ 1 := Eventually.of_forall fun σ => by
    have hu : m (read b j (F σ)) ∈ Set.Icc (0:ℝ) 1 := mean_mem ν b j F hx _
    rw [Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact hu.2
  have pairing (U : Ω → ℝ) (hU : Integrable U ν.toMeasure) :
      (∫ σ, U σ * residual ν b j F X σ ∂ν.toMeasure) =
      (∫ σ, U σ * X σ ∂ν.toMeasure) - ∫ σ, U σ * m (read b j (F σ)) ∂ν.toMeasure := by
    rw [← integral_sub (hU.mul_bdd hX.aestronglyMeasurable h₁)
      (hU.mul_bdd (measurable_row b j hF m).aestronglyMeasurable h₂)]
    exact integral_congr_ae (Eventually.of_forall fun σ => by
      simp only [residual_eq,mul_sub,m])
  rw [pairing _ (integrable_reflected ν b j hF hX hx),pairing _ hZ,hp,he m]

theorem conditional {T : Set Site} (hF : Measurable F) (hX : Measurable X)
    (hx : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) (hd : DependsOn (residual ν b j F X) T)
    (g : Row j → ℝ) :
    let y := residual ν b j F X
    |∫ σ, reflected y σ * y σ ∂ν.toMeasure| ≤
      ∫ σ, |(ν.toMeasure[reflected y | information T]) σ - g (read b j (F σ))| ∂ν.toMeasure := by
  intro y
  refine dual ν b j hF hX hx integrable_condExp ?_ g
  have hy : Measurable y := measurable_residual ν b j hF hX
  have hm : Measurable[information T] y := measurable_local hy hd
  have hi : Integrable (reflected y) ν.toMeasure := integrable_reflected ν b j hF hX hx
  have hp : Integrable (reflected y * y) ν.toMeasure :=
    hi.mul_bdd hy.aestronglyMeasurable (Eventually.of_forall fun σ =>
      (Real.norm_eq_abs _).trans_le (abs_residual ν b j F hx σ))
  have h := condExp_mul_of_stronglyMeasurable_right hm.stronglyMeasurable hp hi
  exact (integral_condExp (μ := ν.toMeasure) (f := reflected y * y) (information_le T)).symm.trans
    (integral_congr_ae h)

/-- The exact cube and the magnetic normalization in the recovery
criterion. No invariance of the spin law is needed for this estimate. -/
theorem lattice {S : LatticeFamily} (hS : IsRawField S) (z : Spacing → Spacing)
    (a : Spacing) (hb : ∀ i, Inside (b i).test) (hX : Measurable X)
    (hd : DependsOn X (location a ⁻¹' cube)) (hx : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1)
    (g : Row j → ℝ) :
    let F := fun σ => (z a).val • S a σ
    let y := residual ν b j F X
    |∫ σ, y (σ ∘ axisReflection 0 0) * y σ ∂ν.toMeasure| ≤
      ∫ σ, |(ν.toMeasure[reflected y | information (location a ⁻¹' cube)]) σ -
        g (read b j (F σ))| ∂ν.toMeasure :=
  conditional ν b j (lattice_scaled hS z a).1 hX hx (depends_lattice ν b j hS z a hb hd) g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Cell

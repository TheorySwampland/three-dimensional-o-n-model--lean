module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Price
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! # Removing the small exceptional set of time collisions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Real
variable {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {w f k : X → ℝ} {N p C : ℝ} {E : Set X}

/-- All estimates use the same volume and the same exponential budget. -/
structure Square (ρ : Measure X) (N : ℝ) (f : X → ℝ) : Prop where
  measurable : Measurable f
  finite : Integrable (fun x => f x ^ 2) ρ
  bound : (∫ x, f x ^ 2 ∂ρ) ≤ budget N

theorem Square.weighted (hf : Square ρ N f) (hw : Measurable w)
    (hb : ∀ x, |w x| ≤ budget N) : Integrable (fun x => w x * f x) ρ :=
  ((memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).mpr
    hf.finite).integrable (by norm_num) |>.bdd_mul hw.aestronglyMeasurable
    (c := budget N) (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hb x))

theorem Square.remainder (hf : Square ρ N f) (hw : Measurable w)
    (hb : ∀ x, |w x| ≤ budget N)
    (he : ρ.real E ≤ exp (-(N^6)) * budget N) :
    |∫ x in E, w x * f x ∂ρ| ≤ budget N * (budget N * exp (-(N^6)/2)) := by
  have h : Integrable (fun x => w x ^ 2) (ρ.restrict E) := by
    refine (integrable_const (budget N ^ 2)).mono' (hw.pow_const (2:ℕ)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have h₁ : (∫ x in E, w x ^ 2 ∂ρ) ≤ exp (-(N^6)) * budget N * budget N ^ 2 := by
    refine (integral_mono h (integrable_const (budget N ^ 2)) fun x => ?_).trans ?_
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  have h₂ : (∫ x in E, f x ^ 2 ∂ρ) ≤ budget N :=
    (setIntegral_le_integral hf.finite (ae_of_all _ fun _ => sq_nonneg _)).trans hf.bound
  refine (OrderedPhase.Wick.abs_integral_mul_le_sqrt h hf.finite.integrableOn).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul (by have := budget_pos N; positivity)]
  have h₀ := budget_pos N
  refine Eq.trans (congrArg Real.sqrt ?_) (Real.sqrt_sq (by positivity :
    0 ≤ budget N * (budget N * exp (-(N^6)/2))))
  rw [mul_pow, mul_pow, sq (exp _), ← exp_add, add_halves]
  ring

theorem Square.compare (hf : Square ρ N f) (hk : Square ρ N k)
    (hN : Large p C N) (hρ : ρ.real Set.univ ≤ budget N) (hw : Measurable w)
    (hb : ∀ x, |w x| ≤ budget N) (hE : MeasurableSet E)
    (he : ρ.real E ≤ exp (-(N^6)) * budget N)
    (h : ∀ x ∉ E, |f x - k x| ≤ exp (-(N^8))) :
    |(∫ x, w x * f x ∂ρ) - (∫ x, w x * k x ∂ρ)| ≤ exp (-(N^6)/4) := by
  have hi := hf.weighted hw hb
  have hj := hk.weighted hw hb
  have hu :
      |(∫ x in Eᶜ, w x * f x ∂ρ) - (∫ x in Eᶜ, w x * k x ∂ρ)| ≤
        budget N * (budget N * exp (-(N^8))) := by
    rw [← integral_sub hi.integrableOn hj.integrableOn, ← Real.norm_eq_abs]
    have hl : ∀ᵐ x ∂ρ.restrict Eᶜ, ‖w x * f x - w x * k x‖ ≤ budget N * exp (-(N^8)) := by
      filter_upwards [ae_restrict_mem hE.compl] with x hx
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hb x) (h x hx) (abs_nonneg _) (budget_pos N).le
    refine (norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top ρ Eᶜ) hl).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((measureReal_mono (Set.subset_univ _)).trans hρ) (mul_pos (budget_pos _) (exp_pos _)).le
  rw [← integral_add_compl hE hi, ← integral_add_compl hE hj]
  refine le_trans ?_ hN.plane_cost
  rw [abs_le] at hu ⊢
  have h₁ := abs_le.mp (hf.remainder hw hb he)
  have h₂ := abs_le.mp (hk.remainder hw hb he)
  constructor <;> linarith only [hu, h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end

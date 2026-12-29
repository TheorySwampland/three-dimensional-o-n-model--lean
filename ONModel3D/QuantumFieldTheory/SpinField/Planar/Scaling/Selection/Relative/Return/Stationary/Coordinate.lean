module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Derivative
import Mathlib.Data.Matrix.Mul

/-! The formal coordinate change is differentiated in the full
power-series ring and then read in the finite stationary quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open MvPowerSeries
open UniqueCFT.Rigidity.Arc (QuotientRing complexSeries complexSeries_constant)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open UniqueCFT.Rigidity.Gradient (pderiv_subst)

variable {ι : Type} [Fintype ι]
    {F G f φ : ι → MvPowerSeries ι ℝ}

theorem coordinate_conjugacy (hG : ∀ i, constantCoeff (G i) = 0)
    (hf : ∀ i, constantCoeff (f i) = 0)
    (hφ : ∀ i, constantCoeff (φ i) = 0)
    (hinv : ∀ i, subst φ (f i) = X i)
    (hstep : ∀ i, step F i = subst f (subst (step G) (φ i))) (i : ι) :
    subst (step F) (f i) = subst f (step G i) := by
  have hf' := hasSubst_of_constantCoeff_zero hf
  have hφ' := hasSubst_of_constantCoeff_zero hφ
  have hG' := hasSubst_of_constantCoeff_zero (step_zero hG)
  have hφG : HasSubst (fun j => subst (step G) (φ j)) := by
    simpa only [substAlgHom_apply] using hφ'.comp hG'
  have hFG : step F = fun j => subst f (subst (step G) (φ j)) := funext hstep
  rw [hFG,← subst_comp_subst_apply hφG hf',← subst_comp_subst_apply hφ' hG',
    hinv,subst_X hG']

theorem root_position_fixed (hF : ∀ i, constantCoeff (F i) = 0)
    (h : ∀ i, subst (step F) (f i) = subst f (step G i)) (M : ℕ) (i : ι) :
    read F M (subst f (step G i)) = read F M (f i) := by
  rw [← h i,read_step hF]

private theorem real_subst_derivative (hf : ∀ i, constantCoeff (f i) = 0)
    (j : ι) (P : MvPowerSeries ι ℝ) :
    pderiv j (subst f P) = ∑ k, subst f (pderiv k P) * pderiv j (f k) := by
  have hfc (i : ι) : constantCoeff (complexSeries ι (f i)) = 0 := by
    rw [complexSeries_constant,hf,Complex.ofReal_zero]
  have hc (p : MvPowerSeries ι ℝ) :
      complexSeries ι (subst f p) = subst (fun i => complexSeries ι (f i)) (complexSeries ι p) :=
    map_subst (hasSubst_of_constantCoeff_zero hf) (h := algebraMap ℝ ℂ) p
  have hinj : Function.Injective (complexSeries ι) := by
    intro x y h
    ext d
    apply Complex.ofReal_injective
    exact congrArg (coeff d) h
  apply hinj
  rw [← complexSeries_pderiv,hc,pderiv_subst hfc,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,hc,complexSeries_pderiv,complexSeries_pderiv]

/-- Read the derivative of each component after substitution into
the detected coordinates. The derivative acts on the original series. -/
def jacobian (F : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (g a : ι → MvPowerSeries ι ℝ) : Matrix ι ι (QuotientRing ι F M) :=
  fun i j => read F M (subst a (pderiv j (g i)))

def derivative (F : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (g : ι → MvPowerSeries ι ℝ) : Matrix ι ι (QuotientRing ι F M) :=
  fun i j => read F M (pderiv j (g i))

theorem coordinate_derivative (hF : ∀ i, constantCoeff (F i) = 0)
    (hf : ∀ i, constantCoeff (f i) = 0)
    (h : ∀ i, subst (step F) (f i) = subst f (step G i)) (M : ℕ) :
    derivative F M f * derivative F M (step F) = jacobian F M (step G) f * derivative F M f := by
  ext i j
  have he := congrArg (fun p => read F M (pderiv j p)) (h i)
  change read F M (pderiv j (subst (step F) (f i))) =
    read F M (pderiv j (subst f (step G i))) at he
  rw [real_subst_derivative (step_zero hF),real_subst_derivative hf] at he
  simp only [map_sum,map_mul,read_step hF] at he
  simpa only [Matrix.mul_apply,derivative,jacobian] using he

variable [DecidableEq ι]

omit [Fintype ι] in
theorem derivative_step (F : ι → MvPowerSeries ι ℝ) (M : ℕ) :
    derivative F M (step F) = 1 + derivative F M F := by
  ext i j
  simp only [derivative,step,map_add,Matrix.add_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rw [pderiv_X_self,map_one,ite_eq_left rfl]
  rw [pderiv_X_of_ne h,map_zero,ite_eq_right h]

theorem coordinate_linearization (hF : ∀ i, constantCoeff (F i) = 0)
    (hf : ∀ i, constantCoeff (f i) = 0)
    (h : ∀ i, subst (step F) (f i) = subst f (step G i)) (M : ℕ) :
    derivative F M f * (1 + derivative F M F) = jacobian F M (step G) f * derivative F M f := by
  rw [← derivative_step]
  exact coordinate_derivative hF hf h M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end

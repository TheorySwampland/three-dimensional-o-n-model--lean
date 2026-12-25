module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Definition
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! The defect as a symmetric form in the outer windows, and the reading of a
window by the centred word, non-gaussianity/summable/triangle.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open MeasureTheory
open Duration (Window window windowed two spread)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped ComplexConjugate

variable {N : ℕ+} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))

theorem continuous_window (w : Window) : Continuous (window i j w) := by
  unfold window Finsupp.sum
  exact continuous_finsetSum _ fun x _ => continuous_const.mul
    ((continuous_coord i j).comp (continuous_apply x))

theorem window_add (f g : Window) (σ : SpinConfiguration N) :
    window i j (f + g) σ = window i j f σ + window i j g σ :=
  Finsupp.sum_add_index' (by simp) fun x a b => by push_cast; ring

theorem window_smul (c : ℝ) (f : Window) (σ : SpinConfiguration N) :
    window i j (c • f) σ = c * window i j f σ := by
  rw [window, Finsupp.sum_smul_index' (by simp), window, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun x _ => by rw [smul_eq_mul]; push_cast; ring

theorem window_neg (f : Window) (σ : SpinConfiguration N) :
    window i j (-f) σ = -window i j f σ := by
  have := window_smul i j (-1) f σ
  simpa using this

theorem window_sub (f g : Window) (σ : SpinConfiguration N) :
    window i j (f - g) σ = window i j f σ - window i j g σ := by
  rw [sub_eq_add_neg, window_add, window_neg, sub_eq_add_neg]

variable {i j ν}

theorem integrable {F : SpinConfiguration N → ℂ} (hF : Continuous F) :
    Integrable F ν.toMeasure :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem re_integral {F : SpinConfiguration N → ℂ} (hF : Continuous F) :
    (∫ σ, F σ ∂ν.toMeasure).re = ∫ σ, (F σ).re ∂ν.toMeasure :=
  (integral_re (integrable hF)).symm

variable (i j ν)

/-- The mean of the product of three legs and a window. -/
def fourth (p f g : Window) : ℂ :=
  ∫ σ, window i j p σ ^ 2 * (conj (window i j f σ) * conj (window i j g σ)) ∂ν.toMeasure

def second (p f : Window) : ℂ := ∫ σ, window i j p σ * conj (window i j f σ) ∂ν.toMeasure

theorem two_eq (p f : Window) : two i j ν p f = (second i j ν p f).re := by
  simp [two, windowed, spread, second]

theorem windowed_eq (p f g : Window) :
    windowed i j ν {p, p} {f, g} = (fourth i j ν p f g).re := by
  simp only [windowed, spread, fourth, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, sq]

theorem continuous_second (p f : Window) :
    Continuous fun σ => window i j p σ * conj (window i j f σ) :=
  (continuous_window i j p).mul (Complex.continuous_conj.comp (continuous_window i j f))

theorem continuous_fourth (p f g : Window) : Continuous fun σ =>
    window i j p σ ^ 2 * (conj (window i j f σ) * conj (window i j g σ)) :=
  ((continuous_window i j p).pow 2).mul
    ((Complex.continuous_conj.comp (continuous_window i j f)).mul
      (Complex.continuous_conj.comp (continuous_window i j g)))

theorem second_add (p f g : Window) :
    second i j ν p (f + g) = second i j ν p f + second i j ν p g := by
  rw [second, second, second, ← integral_add (integrable (continuous_second i j p f))
    (integrable (continuous_second i j p g))]
  exact integral_congr_ae (.of_forall fun σ => by simp only [window_add, map_add]; ring)

theorem second_smul (c : ℝ) (p f : Window) :
    second i j ν p (c • f) = c * second i j ν p f := by
  rw [second, second, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun σ => by
    simp only [window_smul, map_mul, Complex.conj_ofReal]; ring)

theorem fourth_add (p f g k : Window) :
    fourth i j ν p (f + g) k = fourth i j ν p f k + fourth i j ν p g k := by
  rw [fourth, fourth, fourth, ← integral_add (integrable (continuous_fourth i j p f k))
    (integrable (continuous_fourth i j p g k))]
  exact integral_congr_ae (.of_forall fun σ => by simp only [window_add, map_add]; ring)

theorem fourth_smul (c : ℝ) (p f k : Window) :
    fourth i j ν p (c • f) k = c * fourth i j ν p f k := by
  rw [fourth, fourth, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun σ => by
    simp only [window_smul, map_mul, Complex.conj_ofReal]; ring)

theorem fourth_comm (p f g : Window) : fourth i j ν p f g = fourth i j ν p g f :=
  integral_congr_ae (.of_forall fun σ => by
    change _ * (_ * _) = _ * (_ * _); rw [mul_comm (conj (window i j f σ))])

theorem two_add (p f g : Window) : two i j ν p (f + g) = two i j ν p f + two i j ν p g := by
  simp only [two_eq, second_add, Complex.add_re]

theorem two_smul_right (c : ℝ) (p f : Window) : two i j ν p (c • f) = c * two i j ν p f := by
  simp only [two_eq, second_smul, Complex.re_ofReal_mul]

theorem defect_comm (p f g : Window) : defect i j ν p f g = defect i j ν p g f := by
  rw [defect, defect, windowed_eq, windowed_eq, fourth_comm, mul_comm (two i j ν p f)]

theorem defect_add (p f g k : Window) :
    defect i j ν p (f + g) k = defect i j ν p f k + defect i j ν p g k := by
  simp only [defect, windowed_eq, two_add, fourth_add, Complex.add_re]
  ring

theorem defect_smul (c : ℝ) (p f k : Window) :
    defect i j ν p (c • f) k = c * defect i j ν p f k := by
  simp only [defect, windowed_eq, two_smul_right, fourth_smul, Complex.re_ofReal_mul]
  ring

/-- The defect as a bilinear form. -/
def defectForm (p : Window) : LinearMap.BilinForm ℝ Window :=
  LinearMap.mk₂ ℝ (defect i j ν p) (defect_add i j ν p)
    (fun c f k => by rw [defect_smul, smul_eq_mul])
    (fun f k l => by
      rw [defect_comm, defect_add, defect_comm i j ν p k, defect_comm i j ν p l])
    (fun c f k => by rw [defect_comm, defect_smul, defect_comm i j ν p k, smul_eq_mul])

@[simp] theorem defectForm_apply (p f g : Window) :
    defectForm i j ν p f g = defect i j ν p f g := rfl

/-- The two-point function as a linear functional of the outer window. -/
def twoMap (p : Window) : Window →ₗ[ℝ] ℝ where
  toFun := two i j ν p
  map_add' := two_add i j ν p
  map_smul' c f := by rw [two_smul_right, RingHom.id_apply, smul_eq_mul]

@[simp] theorem twoMap_apply (p f : Window) : twoMap i j ν p f = two i j ν p f := rfl

theorem continuous_word (p d : Window) : Continuous (word i j ν p d) := by
  have hp := continuous_window i j p
  have hd := Complex.continuous_conj.comp (continuous_window i j d)
  exact (((hp.pow 2).mul hd).div_const 2).sub (continuous_const.mul hp)

/-- The word reads the defect with the opposite sign. -/
theorem against_word (p d w : Window) :
    against i j ν (word i j ν p d) w = -defect i j ν p d w := by
  have hc : Continuous fun σ => word i j ν p d σ * conj (window i j w σ) :=
    (continuous_word i j ν p d).mul (Complex.continuous_conj.comp (continuous_window i j w))
  rw [against, ← re_integral hc]
  have he : (∫ σ, word i j ν p d σ * conj (window i j w σ) ∂ν.toMeasure) =
      (2:ℂ)⁻¹ * fourth i j ν p d w - (two i j ν p d : ℂ) * second i j ν p w := by
    rw [fourth, second, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((integrable (continuous_fourth i j p d w)).const_mul _)
        ((integrable (continuous_second i j p w)).const_mul _)]
    exact integral_congr_ae (.of_forall fun σ => by simp only [word]; ring)
  rw [he, Complex.sub_re, Complex.re_ofReal_mul, ← two_eq, defect, windowed_eq]
  have : ((2:ℂ)⁻¹ * fourth i j ν p d w).re = (fourth i j ν p d w).re / 2 := by
    rw [show (2:ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    ring
  rw [this]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Local

/-! Symmetry and real bilinearity of the complex reflected pairing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect

open MeasureTheory NonGaussian
open scoped ComplexConjugate

variable {ν : State} {i : Fin 3} {k : ℤ} {F G H : Pair → ℂ}

private theorem swap_re (x y : ℂ) : (conj x * y).re = (conj y * x).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem form_mirror (ν : State) (i : Fin 3) (k : ℤ) (F G : Pair → ℂ) :
    form ν i k (fun z => F (mirror i k z)) (fun z => G (mirror i k z)) =
      form ν i k G F := by
  apply integral_congr_ae
  exact .of_forall fun z => by dsimp only; rw [mirror_mirror, swap_re]

theorem form_symm (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (k : ℤ) (F G : Pair → ℂ) :
    form ν i k F G = form ν i k G F := by
  rw [← form_mirror ν i k F G]
  exact (integral_mirror hν i k (fun z => (conj (F (mirror i k z)) * G z).re)).symm

theorem form_conj (ν : State) (i : Fin 3) (k : ℤ) (F G : Pair → ℂ) :
    form ν i k (fun z => conj (F z)) (fun z => conj (G z)) = form ν i k F G := by
  apply integral_congr_ae
  exact .of_forall fun z => by simp [Complex.mul_re]

theorem integrable_form (ν : State) (i : Fin 3) (k : ℤ)
    (hF : Continuous F) (hG : Continuous G) :
    Integrable (fun z => (conj (F (mirror i k z)) * G z).re)
      (ν.toMeasure.prod ν.toMeasure) :=
  Complex.continuous_re.comp ((Complex.continuous_conj.comp (hF.comp (continuous_mirror i k))).mul hG)
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem form_add_left (ν : State) (i : Fin 3) (k : ℤ)
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    form ν i k (fun z => F z + G z) H = form ν i k F H + form ν i k G H := by
  simp only [form, map_add, add_mul, Complex.add_re]
  exact integral_add (integrable_form ν i k hF hH) (integrable_form ν i k hG hH)

theorem form_add_right (ν : State) (i : Fin 3) (k : ℤ)
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    form ν i k F (fun z => G z + H z) = form ν i k F G + form ν i k F H := by
  simp only [form, mul_add, Complex.add_re]
  exact integral_add (integrable_form ν i k hF hG) (integrable_form ν i k hF hH)

theorem form_sub_left (ν : State) (i : Fin 3) (k : ℤ)
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    form ν i k (fun z => F z - G z) H = form ν i k F H - form ν i k G H := by
  simp only [form, map_sub, sub_mul, Complex.sub_re]
  exact integral_sub (integrable_form ν i k hF hH) (integrable_form ν i k hG hH)

theorem form_sub_right (ν : State) (i : Fin 3) (k : ℤ)
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    form ν i k F (fun z => G z - H z) = form ν i k F G - form ν i k F H := by
  simp only [form, mul_sub, Complex.sub_re]
  exact integral_sub (integrable_form ν i k hF hG) (integrable_form ν i k hF hH)

theorem form_smul_left (ν : State) (i : Fin 3) (k : ℤ) (r : ℝ) (F G : Pair → ℂ) :
    form ν i k (fun z => r • F z) G = r * form ν i k F G := by
  simp only [form, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc]
  simp only [← Complex.real_smul, Complex.smul_re, smul_eq_mul, integral_const_mul]

theorem form_smul_right (ν : State) (i : Fin 3) (k : ℤ) (r : ℝ) (F G : Pair → ℂ) :
    form ν i k F (fun z => r • G z) = r * form ν i k F G := by
  simp only [form, mul_smul_comm, Complex.smul_re, smul_eq_mul, integral_const_mul]

theorem form_sub_self (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (k : ℤ)
    (hF : Continuous F) (hG : Continuous G) :
    form ν i k (fun z => F z - G z) (fun z => F z - G z) =
      form ν i k F F - 2 * form ν i k F G + form ν i k G G := by
  have hd : Continuous (fun z => F z - G z) := hF.sub hG
  rw [form_sub_left ν i k hF hG hd, form_sub_right ν i k hF hF hG,
    form_sub_right ν i k hG hF hG, form_symm hν i k G F]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect

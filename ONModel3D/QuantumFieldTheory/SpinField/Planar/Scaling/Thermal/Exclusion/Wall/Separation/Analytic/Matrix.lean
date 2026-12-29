module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Adjugate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Ward

/-! The transported coefficient is a linear observation of a
three-dimensional adjugate. The estimates need three evaluations
of that matrix polynomial, with no moving stress at a complex point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open MeasureTheory
open Delete.Exterior.Packing (Active History sites Admits)
open scoped Classical

abbrev Matrix3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev TensorRead (E J : Type*) := Slots E J → E → J → Matrix3 →ₗ[ℝ] ℝ

variable {E J : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [Fintype J]
    {ν : Measure E} {c δ : ℝ} {s : Slots E J}
    {V : E → Matrix3} {L : TensorRead E J}

def transport (V : E → Matrix3) (L : TensorRead E J) (s : Slots E J)
    (t : ℝ) (y : E) (j : J) := L s y j ((1 + t • V y).adjugate)

def matrixCoefficients (V : E → Matrix3) (L : TensorRead E J) : Coefficients E J :=
  fun s d y j => L s y j (adjCoeff (V y) d)

omit [NormedAddCommGroup E] [MeasurableSpace E] [Fintype J] in
theorem transport_eq (V : E → Matrix3) (L : TensorRead E J) (s : Slots E J)
    (t : ℝ) (y : E) (j : J) :
    transport V L s t y j = ∑ d : Fin 3, t^d.val * matrixCoefficients V L s d y j := by
  simp only [transport,adjugate_sum,map_sum,map_smul,smul_eq_mul,matrixCoefficients]

private def interpolate (a b e : ℝ) (d : Fin 3) :=
  ![a,(2:ℝ)⁻¹*(b-e),(2:ℝ)⁻¹*(b+e)-a] d

omit [NormedAddCommGroup E] [MeasurableSpace E] [Fintype J] in
private theorem interpolate_eq (V : E → Matrix3) (L : TensorRead E J) (s : Slots E J)
    (y : E) (j : J) (d : Fin 3) :
    matrixCoefficients V L s d y j =
      interpolate (transport V L s 0 y j) (transport V L s 1 y j)
        (transport V L s (-1) y j) d := by
  fin_cases d <;> simp [matrixCoefficients,adjCoeff,interpolate,transport,sub_eq_add_neg,mul_add]

private theorem interpolate_le (a b e : ℝ) (d : Fin 3) :
    |interpolate a b e d| ≤ |a| + |b| + |e| := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have he := abs_nonneg e
  fin_cases d
  · change |a| ≤ _
    linarith
  · change |(2:ℝ)⁻¹*(b-e)| ≤ _
    rw [abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    linarith [abs_sub b e]
  change |(2:ℝ)⁻¹*(b+e)-a| ≤ _
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
  linarith [abs_add_le b e]

theorem matrix_active (h₀ : Active ν c δ s (transport V L s 0))
    (h₁ : Active ν c δ s (transport V L s 1))
    (h₂ : Active ν c δ s (transport V L s (-1))) (d : Fin 3) :
    Active ν c (3*δ) s (matrixCoefficients V L s d) := by
  filter_upwards [h₀,h₁,h₂] with y ha hb he
  constructor
  · simp_rw [interpolate_eq]
    refine (Finset.sum_le_sum fun j _ => interpolate_le _ _ _ _).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    linarith only [ha.1,hb.1,he.1]
  intro hx j
  rw [interpolate_eq,ha.2 hx,hb.2 hx,he.2 hx]
  fin_cases d <;> simp [interpolate]

omit [NormedAddCommGroup E] [MeasurableSpace E] [Fintype J] in
theorem matrix_continuous [TopologicalSpace E]
    (h₀ : ∀ j, Continuous (fun y => transport V L s 0 y j))
    (h₁ : ∀ j, Continuous (fun y => transport V L s 1 y j))
    (h₂ : ∀ j, Continuous (fun y => transport V L s (-1) y j)) (d : Fin 3) (j : J) :
    Continuous (fun y => matrixCoefficients V L s d y j) := by
  simp_rw [interpolate_eq]
  fin_cases d
  · exact h₀ j
  · exact continuous_const.mul ((h₁ j).sub (h₂ j))
  exact (continuous_const.mul ((h₁ j).add (h₂ j))).sub (h₀ j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end

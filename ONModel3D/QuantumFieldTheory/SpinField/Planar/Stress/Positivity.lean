module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear

/-!
# Positivity in the translation Ward normalization

Testing reflection positivity on a single diagonal stress at positive
time fixes the sign of the two-point coefficient. The three-point
response of a split insertion rules out a zero denominator.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

open Fixed ScalarStressKernel

namespace ReflectionTest

private def p : Point 2 := ![1, 0, 0]
private def A : Tensor := polarization .diagonal

private def single : PositiveWord 2 (Fin 2) where
  length := 1
  label := fun _ => .inr A
  point := fun _ => p
  distinct := Function.injective_of_subsingleton _
  positive := fun _ => zero_lt_one

private def Q : Tensor := QFTInfra.CFT.reflection (axis (0 : Axis 2))

private theorem reflected_point : Q.mulVec p = -p := by
  funext i
  fin_cases i <;> norm_num [Q, QFTInfra.CFT.reflection, radius, p, axis, Pi.single_apply,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.one_apply, Fin.sum_univ_three]

private theorem reflected_label : Q * A * Q.transpose = A := by
  have hQ : Q = !![-1, 0, 0; 0, 1, 0; 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, QFTInfra.CFT.reflection, radius, axis, Pi.single_apply,
        Matrix.vecMulVec_apply, Matrix.one_apply, Fin.sum_univ_three]
  rw [hQ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, polarization, Matrix.mul_apply, Fin.sum_univ_three]

private theorem pairing_eq (G : ScalarStressKernel 2 (Fin 2)) :
    reflectedPairing G single single = G 2 ![.inr A, .inr A] ![-p, p] := by
  have hl : Fin.append (transform Q ∘ single.label) single.label = ![.inr A, .inr A] := by
    change Fin.append (fun _ : Fin 1 => Sum.inr (α := Fin 2) (Q * A * Q.transpose))
      (fun _ : Fin 1 => .inr A) = _
    rw [reflected_label]
    funext i
    fin_cases i <;> rfl
  have hx : Fin.append (fun i => Q.mulVec (single.point i)) single.point = ![-p, p] := by
    change Fin.append (fun _ : Fin 1 => Q.mulVec p) (fun _ : Fin 1 => p) = _
    rw [reflected_point]
    funext i
    fin_cases i <;> rfl
  change G 2 (Fin.append (transform Q ∘ single.label) single.label)
    (Fin.append (fun i => Q.mulVec (single.point i)) single.point) = _
  rw [hl, hx]

private theorem spatial_translation {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    (hp : G.IsPrimary (fun _ => Δ)) :
    G 2 ![.inr A, .inr A] ![0, p+p] = G 2 ![.inr A, .inr A] ![-p, p] := by
  have hn : -p ≠ p := by
    intro h
    have : -(1 : ℝ) = 1 := congrFun h 0
    norm_num at this
  have he := (hp 2 ![.inr A, .inr A] ![-p, p] (Geometry.injective_two hn)).1
    1 p 1 (by simp) one_pos
  have hl : transform (1 : Tensor) ∘ ![Sum.inr (α := Fin 2) A, .inr A] =
      ![.inr A, .inr A] := by
    funext i
    fin_cases i <;> simp [transform]
  have hx : (fun i => (1 : ℝ) • (1 : Tensor).mulVec (![-p, p] i) + p) = ![0, p+p] := by
    funext i
    fin_cases i <;> simp
  rw [hl, hx, Real.one_rpow, one_mul] at he
  exact he

private theorem pairing_positive {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    (hc : G.IsConformal (fun _ => Δ)) : 0 ≤ G 2 ![.inr A, .inr A] ![0, p+p] := by
  rw [spatial_translation hc.primary, ← pairing_eq G]
  simpa using hc.positive 1 (fun _ => single) (fun _ => 1)

private theorem radius_two : radius (p+p) = 2 := by
  rw [← two_smul ℝ, Geometry.radius_smul (by norm_num : (0 : ℝ) ≤ 2)]
  change 2 * Real.sqrt (∑ i : Fin 3, p i ^ 2) = 2
  norm_num [p, Fin.sum_univ_three]

private theorem contraction_two : reflectedPair (p+p) A A = 2 := by
  have hQ : reflection (p+p) = Q := by
    rw [reflection, Geometry.interaction_radius, radius_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, QFTInfra.CFT.reflection, radius, p, axis, Pi.single_apply,
        Matrix.vecMulVec_apply, Fin.sum_univ_three]
  simp only [reflectedPair, hQ, reflected_label]
  exact polarization_norm .diagonal

/-- A single positive-time word measures the sign of the stress coefficient. -/
theorem coefficient_nonneg {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}
    (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B)
    (ht : HasStressThreePoint G Δ) : 0 ≤ stressCoefficient Δ B := by
  have hy : p + p ≠ 0 := by
    intro h
    have hr := radius_two
    rw [h] at hr
    norm_num [radius] at hr
  have hn := pairing_positive hc
  rw [twoPoint_of_splitting hc ht hs _ hy A A (polarization_symm .diagonal)
    (polarization_trace .diagonal) (polarization_trace .diagonal), contraction_two,
    radius_two] at hn
  linarith

end ReflectionTest

/-- A nonzero Ward response and a jointly reflection-positive split
kernel force the parameter in the splitting formula to be positive. -/
theorem positive_of_splitting {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}
    (hΔ : 0 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hs : HasPointSplitting G Δ B) (ht : HasStressThreePoint G Δ) : 0 < B := by
  have hn := ReflectionTest.coefficient_nonneg hc hs ht
  refine lt_of_le_of_ne ?_ (nonzero_of_splitting hΔ hs ht).symm
  by_contra! hb
  exact hn.not_gt (div_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_pos_of_neg (by positivity) hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

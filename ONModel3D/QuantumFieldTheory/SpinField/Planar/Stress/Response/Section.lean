module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Antipodal

/-! An exact detector for the diagonal part of the XY three-point kernel.
The magnetic points are the endpoints of a unit segment on the third axis.
The tensor center moves in the plane through the first endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT Geometry
open scoped Topology ContDiff

/-- Tensor center and two magnetic positions. -/
abbrev Triple := Point 2 × Config 2 2

def pole : Point 2 := ![0, 0, 1]

def planar (s t : ℝ) : Point 2 := ![s, t, 0]

def sectionPoint (s t : ℝ) : Triple := (planar s t, ![0, pole])

def diagonalEntry (G : ScalarStressKernel 2 (Fin 2)) (p : Triple) : ℝ :=
  G 3 ![.inr (polarization .diagonal), .inl 0, .inl 0] ![p.1, p.2 0, p.2 1]

theorem pole_ne_zero : pole ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h 2)

theorem planar_ne_pole (s t : ℝ) : planar s t ≠ pole := by
  intro h
  exact zero_ne_one (congrFun h 2)

theorem planar_ne_zero {s t : ℝ} (h : 0 < s ^ 2 + t ^ 2) : planar s t ≠ 0 := by
  intro he
  have hs : s = 0 := congrFun he 0
  have ht : t = 0 := congrFun he 1
  simp [hs, ht] at h

theorem dist_to_pole (s t : ℝ) :
    radius (planar s t - pole) = Real.sqrt (s ^ 2 + t ^ 2 + 1) := by
  norm_num [planar, pole, radius, Fin.sum_univ_succ, add_assoc]

theorem dist_to_origin (s t : ℝ) :
    radius (planar s t) = Real.sqrt (s ^ 2 + t ^ 2) := by
  norm_num [planar, radius, Fin.sum_univ_succ]

private theorem inverse_difference {s t : ℝ} {w : ℝ}
    (hw : 0 < w) (he : w = s ^ 2 + t ^ 2) :
    inversion (0 - planar s t) - inversion (pole - planar s t) =
      (w * (w + 1))⁻¹ • (![-s, -t, -w] : Point 2) := by
  have hw' : 0 < w + 1 := by positivity
  rw [inversion, inversion, zero_sub, radius_neg, dist_to_origin, ← he,
    ← neg_sub (planar s t) pole, radius_neg, dist_to_pole, ← he,
    Real.sq_sqrt hw.le, Real.sq_sqrt hw'.le]
  funext i
  fin_cases i <;> simp [Pi.smul_apply, planar, pole] <;> field_simp <;> ring

private theorem diagonal_polarization {s t : ℝ} {w : ℝ}
    (hw : 0 < w) (he : w = s ^ 2 + t ^ 2) :
    contraction (polarization .diagonal) (threePointPolarization (planar s t) 0 pole) =
      (s ^ 2 - t ^ 2) / (w * (w + 1)) := by
  change contraction _ (angular _) = _
  rw [inverse_difference hw he, angular_smul (by positivity)]
  have hr : radius (![-s, -t, -w] : Point 2) ^ 2 = w * (w + 1) := by
    rw [radius_sq]
    simp [dotProduct, Fin.sum_univ_succ]
    rw [he]
    ring
  rw [angular, contraction_trace_adjustment, polarization_trace, mul_zero, sub_zero, hr]
  norm_num [polarization, contraction, Matrix.vecMulVec_apply, Fin.sum_univ_three, div_eq_mul_inv]
  ring

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

theorem diagonal_section (hg : HasStressThreePoint G Δ)
    {s t : ℝ} (hw : 0 < s ^ 2 + t ^ 2) :
    diagonalEntry G (sectionPoint s t) = transverse Δ s t := by
  change G 3 ![.inr (polarization .diagonal), .inl 0, .inl 0] ![planar s t, 0, pole] = _
  rw [hg 0 0 (planar s t) 0 pole (planar_ne_zero hw)
    (planar_ne_pole s t) pole_ne_zero.symm _, ite_eq_left rfl]
  have hr : radius (0 - pole) = 1 := by
    rw [zero_sub, radius_neg]
    norm_num [radius, pole, Fin.sum_univ_succ]
  rw [hr, Real.one_rpow, sub_zero, dist_to_origin, dist_to_pole]
  change _ * _ * contraction (polarization .diagonal) _ = _
  have hw' : 0 < s ^ 2 + t ^ 2 + 1 := by positivity
  rw [diagonal_polarization hw rfl, transverse, profile, fifth_sqrt hw, fifth_sqrt hw']
  have haux {w : ℝ} (h : 0 < w) : (Real.sqrt w ^ 5)⁻¹ =
      ((Real.sqrt w) ^ 3 * w)⁻¹ := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, Real.sq_sqrt h.le]
  rw [haux hw, haux hw']
  simp only [div_eq_mul_inv, mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end

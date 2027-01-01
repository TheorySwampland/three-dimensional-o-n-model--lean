module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Bound

/-! Change coordinates in the insertion before evaluating its direction. The
right factor is the derivative of the same reparametrization used by the
ordinary cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Module WordJet PowerSeries Selection.Path
open scoped Classical

variable {I X : Type} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (b : Basis I ℝ X)
    (R : FormalMultilinearSeries ℝ X X) (f : I → X → Direction)

def component (i : I) (y : X) : FormalMultilinearSeries ℝ X ℝ :=
  ((b.coord i).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ X y)).compFormalMultilinearSeries
    R.derivSeries

omit [Fintype I] in
theorem component_coeff (i : I) (x y : X) (n : ℕ) :
    coeff n (Profile.ray (component b R i y) x) = b.repr (R.derivSeries n (fun _ => x) y) i := by
  rw [Profile.ray,coeff_mk]
  rfl

def pull (x y : X) : Direction :=
  ∑ i, Profile.ray ((Arm.represent (f i)).comp R) x * Profile.ray (component b R i y) x

theorem pull_graded (y : X) : Arm.Graded (fun x => pull b R f x y) :=
  Arm.Graded.sum fun _ _ => (Profile.ray_graded _).mul (Profile.ray_graded _)

theorem pull_add (x y z : X) : pull b R f x (y+z) = pull b R f x y + pull b R f x z := by
  rw [pull,pull,pull,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add]
  refine congrArg (_ * ·) ?_
  ext n
  simp only [component_coeff,map_add,Finsupp.add_apply]

theorem pull_smul (x y : X) (a : ℝ) : pull b R f x (a • y) = C a * pull b R f x y := by
  rw [pull,pull,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (C a)]
  refine congrArg (_ * ·) ?_
  ext n
  simp only [component_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul,coeff_C_mul]

theorem pull_zero (hg : ∀ i, Arm.Graded (f i)) (x y : X) :
    constantCoeff (pull b R f x y) =
      ∑ i, b.repr (R 1 (fun _ => y)) i * constantCoeff (f i 0) := by
  rw [pull,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,← coeff_zero_eq_constantCoeff_apply,TreeJet.origin,Series.origin_comp,
    ← coeff_zero_eq_constantCoeff_apply,TreeJet.origin]
  have hc : origin (component b R i y) = b.repr (R 1 (fun _ => y)) i := by
    change b.repr (origin R.derivSeries y) i = _
    rw [Series.origin_deriv]
  rw [hc,mul_comm]
  exact congrArg (_ * ·) (((hg i).diagonal 0 (0:X)).trans (coeff_zero_eq_constantCoeff_apply _))

theorem pull_linear (hg : ∀ i, Arm.Graded (f i)) (x y : X) (L : X →ₗ[ℝ] ℝ)
    (he : ∀ i, constantCoeff (f i 0) = L (b i)) :
    constantCoeff (pull b R f x y) = L (R 1 (fun _ => y)) := by
  rw [pull_zero b R f hg]
  conv_rhs => rw [← b.sum_repr (R 1 (fun _ => y)),map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,he,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end

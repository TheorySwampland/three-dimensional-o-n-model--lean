module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Metric

/-! Normalize the insertion directions by the full matrix of formal
series, before passing to any quotient used for calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert

open MvPowerSeries
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι (MvPowerSeries ι ℝ)}

theorem det_unit (h : B.map constantCoeff = 1) : IsUnit B.det := by
  obtain ⟨J,hJ,_,_⟩ := Return.Local.inverse_of_constant (show constantCoeff.mapMatrix B = 1 from h)
  exact Matrix.isUnit_det_of_left_inverse hJ

theorem inverse_mul (h : B.map constantCoeff = 1) : B⁻¹ * B = 1 :=
  B.nonsing_inv_mul (det_unit h)

variable {X : Type*} [AddCommMonoid X] [Module (MvPowerSeries ι ℝ) X]

def normalize (B : Matrix ι ι (MvPowerSeries ι ℝ)) (D : X → ι → X) (x : X) (i : ι) : X :=
  ∑ j, (B⁻¹ j i) • D x j

theorem recover (h : B.map constantCoeff = 1) (D : X → ι → X) (x : X) (i : ι) :
    D x i = ∑ j, B j i • normalize B D x j := by
  symm
  simp only [normalize,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  have hs (k : ι) : (∑ j, (B j i * B⁻¹ k j) • D x k) = ((B⁻¹ * B) k i) • D x k := by
    simp only [Matrix.mul_apply,Finset.sum_smul,mul_comm]
  simp only [hs,inverse_mul h]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

variable {R : Type} [CommRing R]

/-- Every specialization of the formal frame is a matrix unit. -/
def change (h : B.map constantCoeff = 1) (φ : MvPowerSeries ι ℝ →+* R) :
    Letter.Period.Metric.Change ι R :=
  Units.map φ.mapMatrix.toMonoidHom (B.nonsingInvUnit (det_unit h))

@[simp] theorem change_val (h : B.map constantCoeff = 1) (φ : MvPowerSeries ι ℝ →+* R) :
    (change h φ).val = B.map φ := rfl

@[simp] theorem change_inv_val (h : B.map constantCoeff = 1) (φ : MvPowerSeries ι ℝ →+* R) :
    ((change h φ)⁻¹).val = (B⁻¹).map φ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert
end

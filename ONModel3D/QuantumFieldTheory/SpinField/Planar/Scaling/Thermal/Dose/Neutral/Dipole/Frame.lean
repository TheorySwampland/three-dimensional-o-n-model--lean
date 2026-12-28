module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Word

/-! Any two directions of a radial trace can be compared in
the crossing plane by an orthogonal transformation fixing the
reference axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Matrix

def unitAxis : Point 2 := axis 0

theorem axis_unit : radius unitAxis = 1 := by simp [unitAxis,axis,radius,Pi.single_apply]

theorem point_one : point 1 = unitAxis := by
  ext i
  fin_cases i <;> simp [point,unitAxis,axis]

theorem point_neg (z : ℂ) : point (-z) = -point z := by
  ext i
  fin_cases i <;> simp [point]

theorem point_mul (t : ℝ) (z : ℂ) : point (t*z) = t • point z := by
  ext i
  fin_cases i <;> simp [point]

theorem point_unit {z : ℂ} (hz : ‖z‖ = 1) : radius (point z) = 1 :=
  (Crossing.Mobius.point_radius z).trans hz

theorem align {v w : Point 2} (hv : radius v = radius w) :
    ∃ U : Tensor, U.transpose * U = 1 ∧ U.mulVec v = w ∧
      ∀ u : Point 2, (v-w) ⬝ᵥ u = 0 → U.mulVec u = u := by
  by_cases he : v = w
  · exact ⟨1,by simp,by rw [he,one_mulVec],fun u _ => one_mulVec u⟩
  have hp := radius_pos (sub_ne_zero.mpr he)
  refine ⟨Stress.reflection (v-w),reflection_orthogonal (sub_ne_zero.mpr he),?_,?_⟩
  · have hr : 2 * ((v-w) ⬝ᵥ v) = radius (v-w)^2 := by
      rw [radius_sq,dotProduct_sub]
      simp only [sub_dotProduct,dotProduct_comm w v,← radius_sq,hv]
      ring
    rw [reflection_apply,div_mul_eq_mul_div,hr,div_self (sq_pos_of_pos hp).ne',
      one_smul,sub_sub_cancel]
  intro u hu
  rw [reflection_apply,hu,mul_zero,zero_smul,sub_zero]

theorem complex_direction {v : Point 2} (hv : radius v = 1) :
    ∃ (z : ℂ) (U : Tensor), ‖z‖ = 1 ∧ U.transpose * U = 1 ∧
      U.mulVec unitAxis = unitAxis ∧ U.mulVec (point z) = v := by
  let z : ℂ := ⟨v 0,Real.sqrt (v 1 ^ 2 + v 2 ^ 2)⟩
  have hz : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← hv,Complex.sq_norm,Complex.normSq_apply,radius_sq]
    simp only [z,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,← sq,Real.sq_sqrt
      (add_nonneg (sq_nonneg (v 1)) (sq_nonneg (v 2)))]
    ring_nf
    rfl
  obtain ⟨U,hU,he,hs⟩ := align ((point_unit hz).trans hv.symm)
  refine ⟨z,U,hz,hU,hs _ ?_,he⟩
  simp [unitAxis,axis,point,z,Matrix.vecHead]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end

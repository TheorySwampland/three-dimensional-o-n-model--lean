module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Density
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The supporting power gives an actual majorant for the whole
positive frequency spectrum, with the field's own amplitude. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Set MeasureTheory Filter Real
open Critical Collision NonGaussian
open scoped ENNReal

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {q : ℝ}

theorem cap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hu : ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    axialSpectrum Q ≤ (volume.restrict (Ioi 0)).withDensity
      (fun y : ℝ => ENNReal.ofReal (exp 1 * line Q 1 * y ^ (q-1))) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨m,hm⟩ := mass_law hν hS hp hQ hg
  have := hm.locallyFinite
  have hs : ∀ᵐ x ∂shell m, x ∈ Ioi (0:ℝ) := shell_energy hm.nonneg
  rw [axialSpectrum_eq_shell hν hS hp hQ hm,
    ← Measure.restrict_eq_self_of_ae_mem hs,density,restrict_withDensity measurableSet_Ioi]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' := mem_Ioi.mp hy
  have hi := inv_pos.mpr hy'
  refine (mass_below hy' (hm.integrable _ hi)).trans (ENNReal.ofReal_le_ofReal ?_)
  have ha : laplace m y⁻¹ = line Q y⁻¹ * y⁻¹ :=
    ((eq_div_iff hi.ne').mp (hm.axis _ hi)).symm
  rw [ha]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hu _ hi) hi.le)
    (exp_pos 1).le).trans_eq ?_
  rw [inv_rpow hy'.le,← rpow_neg hy'.le,neg_neg,rpow_sub hy',rpow_one,div_eq_mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

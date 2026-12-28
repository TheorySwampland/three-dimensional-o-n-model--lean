module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Singlet.Read
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Wick

/-! Averaging the charge orderings projects onto the Cartesian
trace on each of the two antipodal pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical Critical.Interaction Crossing Crossing.Mobius Finset

set_option maxHeartbeats 1800000 in
theorem average (P : (Fin 4 → Fin 2) → ℝ) :
    (∑ l, (polarization alternating l + polarization reversed l) / 2 * P l) =
    (∑ i : Fin 2, ∑ j : Fin 2, P ![j,j,i,i]) / 4 := by
  rw [← Equiv.sum_comp Wick.labels]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two]
  norm_num [polarization,Wick.labels_apply,alternating,reversed,
    Fin.prod_univ_four,Complex.mul_re,Complex.mul_im]
  ring

theorem trace (K : Kernel 2) (Δ : ℝ) {r : ℝ} (hr : 0 < r) :
    Bond.Singlet.read K Δ r + 1 =
      (4*r)^(2*Δ) * ((∑ i : Fin 2, ∑ j : Fin 2,
        K 4 ![j,j,i,i] (point ∘ frame r)) / 4) := by
  let P (l : Fin 4 → Fin 2) := K 4 l (point ∘ frame r)
  have ha := average P
  unfold P at ha
  rw [Bond.Singlet.read,sub_add_cancel]
  unfold pattern
  erw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,← mul_add,mul_div_assoc,
    ← ha,← sum_add_distrib,Finset.sum_div]
  refine congrArg ((4*r)^(2*Δ) * ·) (sum_congr rfl fun l _ => ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end

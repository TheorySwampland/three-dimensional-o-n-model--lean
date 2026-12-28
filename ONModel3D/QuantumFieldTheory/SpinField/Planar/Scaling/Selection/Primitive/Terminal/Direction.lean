module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Controlled

/-! The limiting equation along the base arc and along the new control.
Both follow from the same coefficient system, including at a stationary
arc on a singular branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open PowerSeries

variable {ι α : Type} [Fintype ι] (T : Observation ι α)

theorem Observation.base (A : Surface ι) (a : Arc ι) (hA : ∀ p, constantCoeff (A p) = a p) :
    T.Controlled a (fun z => constantCoeff (T.series A terminalRatio z)) := by
  refine ⟨fun z => T.initial A terminalRatio z,fun z => ?_⟩
  have he : constantCoeff (grade (orderAt 0) (T.series A terminalRatio z)) =
      constantCoeff (∑ i, T.series A terminalRatio (T.shift z i) *
        grade (orderAt 0) (A (MvPowerSeries.X i))) := by
    apply PowerSeries.ext
    intro k
    rw [← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply]
    apply T.euler_at A terminalRatio (orderAt 0) (by simp [orderAt]) (0,k)
    intro d hd
    have hz : d.1 = 0 := Nat.eq_zero_of_le_zero hd.1
    simp only [terminalRatio,orderAt,hz,Nat.cast_zero,zero_mul,add_zero,↓reduceIte]
    by_cases hk : k = 0
    · have hzero : d.2 = 0 := Nat.eq_zero_of_le_zero (hd.2.trans_eq hk)
      simp [hk,hzero]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)
  simp only [map_sum,map_mul,base_grade,hA] at he
  apply X_mul_cancel
  rw [he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Observation.transverse {n : ℕ} (A : Surface ι) (v : ι × Fin n → Series)
    (hv : ∀ i, derivative (A (MvPowerSeries.X i)) = speed v i) (z : α) :
    derivative (T.series A terminalRatio z) =
      ∑ i, T.series A terminalRatio (T.shift z i) * speed v i := by
  let w (r : Degree) : ℂ := r.1
  have he : grade w (T.series A terminalRatio z) =
      ∑ i, T.series A terminalRatio (T.shift z i) * grade w (A (MvPowerSeries.X i)) := by
    apply entry_ext
    intro r
    apply T.euler_at A terminalRatio w (by simp [w]) r
    intro d hd
    by_cases hr : r.1 = 0
    · have hz : d.1 = 0 := Nat.eq_zero_of_le_zero (hd.1.trans_eq hr)
      simp [w,hr,hz]
    rw [terminalRatio,ite_eq_right hr]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr)
  simp only [w,transverse_grade,hv] at he
  apply X_mul_cancel
  rw [he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end

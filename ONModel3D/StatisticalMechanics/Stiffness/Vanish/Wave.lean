module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Symbol

/-! The lattice coefficients of an integrable function on the period cube.
The constant and the shifted waves have coefficients at one site, and a symbol
without displacement recovers its kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish

open MeasureTheory Ward

theorem wave_sub (x : Site) (l k : Momentum) : wave x (l - k) = wave x l * wave (-x) k := by
  simp only [wave, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Pi.neg_apply, Int.cast_neg]
  ring

theorem wave_mul_neg (x : Site) (k : Momentum) : wave x k * wave (-x) k = 1 := by
  rw [← wave_add, add_neg_cancel, wave_zero]

theorem wave_single_re (i : Fin 3) (k : Momentum) :
    (wave (Pi.single i 1) k).re = Real.cos (k i) := by
  rw [wave_single, Complex.exp_ofReal_mul_I_re, Int.cast_one, one_mul]

theorem isCompact_zone : IsCompact zone := isCompact_Icc

theorem measurableSet_zone : MeasurableSet zone := measurableSet_Icc

theorem integral_wave (x : Site) :
    (∫ k in zone, wave x k) = if x = 0 then (2 * (Real.pi : ℂ)) ^ 3 else 0 := by
  have h := (reads_delta (d := 3)).value x
  simp only [mul_one] at h
  refine h.trans ?_
  split_ifs <;> simp

/-- The lattice coefficient of an integrable function on the period cube. -/
def coefficient (G : Momentum → ℂ) (x : Site) : ℂ :=
  (∫ k in zone, wave x k * G k) / (2 * (Real.pi : ℂ)) ^ 3

theorem period_ne_zero : (2 * (Real.pi : ℂ)) ^ 3 ≠ 0 := by simp [Real.pi_ne_zero]

theorem coefficient_one (x : Site) : coefficient (fun _ => 1) x = if x = 0 then 1 else 0 := by
  simp only [coefficient, mul_one, integral_wave]
  split_ifs
  · exact div_self period_ne_zero
  · exact zero_div _

theorem coefficient_wave (k : Momentum) (y x : Site) :
    coefficient (fun l => wave y (l - k)) x = if x = -y then wave (-y) k else 0 := by
  simp only [coefficient, wave_sub, ← mul_assoc, ← wave_add, integral_mul_const,
    integral_wave, add_eq_zero_iff_eq_neg]
  split_ifs
  · rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ period_ne_zero]
  · rw [zero_mul, zero_div]

theorem coefficient_symbol {K : Site → ℝ} {F : Momentum → ℂ} (h : HasSymbol K 0 F) (x : Site) :
    coefficient F x = K x := by
  rw [h.2.2 x]
  simp only [coefficient, wave, Pi.zero_apply, add_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish
end

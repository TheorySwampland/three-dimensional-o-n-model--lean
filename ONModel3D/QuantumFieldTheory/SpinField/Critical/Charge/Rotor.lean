module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Radial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! A radial variable and an independent circle angle. Only the angular
law is normalized, so strict signs of integrals survive the specialization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory Set QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

abbrev Profile := { w : ℝ → ℝ // LineWeight w }

abbrev Rotor := unitInterval × Circle

def lineLaw (w : Profile) : Measure unitInterval :=
  volume.withDensity (fun u : unitInterval => ENNReal.ofReal (w.val u.val))

instance (w : Profile) : IsFiniteMeasure (lineLaw w) := by
  obtain ⟨C,hC⟩ := w.property.bounded
  apply isFiniteMeasure_withDensity
  have h : ∀ u : unitInterval, ENNReal.ofReal (w.val u.val) ≤ ENNReal.ofReal C :=
    fun u => ENNReal.ofReal_le_ofReal (hC u.val u.property)
  exact ne_of_lt ((lintegral_mono h).trans_lt (by simp [lintegral_const]))

theorem integral_lineLaw (w : Profile) (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u.val ∂lineLaw w) = ∫ x in Ico (0 : ℝ) 1, f x * w.val x := by
  have hm : Measurable (fun u : unitInterval => ENNReal.ofReal (w.val u.val)) :=
    (w.property.measurable.comp measurable_subtypeVal).ennreal_ofReal
  rw [lineLaw,integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    ← integral_Icc_eq_integral_Ico,← integral_subtype measurableSet_Icc]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (w.property.nonneg u.val u.property),smul_eq_mul,mul_comm]

theorem integral_lineLaw_moment (w : Profile) (n j : ℕ) :
    (∫ u : unitInterval, u.val ^ j * (1-u.val)^(n-j) ∂lineLaw w) = radial n w.val j :=
  integral_lineLaw w (fun u => u ^ j * (1-u)^(n-j))

theorem lineLaw_mass_pos (w : Profile) : 0 < (lineLaw w).real univ := by
  have h := w.property.radial_pos 0 0
  rw [← integral_lineLaw_moment w] at h
  simpa using h

instance (w : Profile) : NeZero (lineLaw w) := by
  constructor
  intro h
  have hp := lineLaw_mass_pos w
  simp [h] at hp

def rotorLaw (w : Profile) : Measure Rotor := (lineLaw w).prod XY.uniform

instance (w : Profile) : IsFiniteMeasure (rotorLaw w) := by unfold rotorLaw; infer_instance

instance (w : Profile) : NeZero (rotorLaw w) := by
  constructor
  apply Measure.measure_univ_ne_zero.mp
  rw [rotorLaw,← univ_prod_univ,Measure.prod_prod,show XY.uniform univ = 1 from measure_univ,mul_one]
  exact Measure.measure_univ_ne_zero.mpr (NeZero.ne _)

theorem angular_orthogonality (p q : ℕ) :
    (∫ z : Circle, (z : ℂ)^p * conj ((z : ℂ)^q) ∂XY.uniform) = if p = q then 1 else 0 := by
  have hrepr (z : Circle) :
      (z : ℂ)^p * conj ((z : ℂ)^q) = ((z ^ ((p : ℤ) - q) : Circle) : ℂ) := by
    rw [zpow_sub,zpow_natCast,zpow_natCast,Circle.coe_mul,Circle.coe_inv_eq_conj,
      Circle.coe_pow,Circle.coe_pow]
  simp_rw [hrepr]
  by_cases hpq : p = q
  · simp [hpq]
  · let d := (p : ℤ) - q
    have hd : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by unfold d; omega)
    let a := Circle.exp (Real.pi / (d : ℝ))
    have ha : a^d ≠ 1 := by
      unfold a
      rw [← Circle.exp_intCast_mul,mul_div_cancel₀ _ hd]
      exact Circle.exp_pi_ne_one
    have hn : ((a^d : Circle) : ℂ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun h => ha (Circle.ext h))
    have hi := integral_mul_left_eq_self (μ := XY.uniform) (fun z : Circle => ((z^d : Circle) : ℂ)) a
    simp only [mul_zpow,Circle.coe_mul,integral_const_mul] at hi
    rw [ite_eq_right hpq]
    apply (mul_eq_zero.mp _).resolve_left hn
    rw [sub_mul,one_mul,hi,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end

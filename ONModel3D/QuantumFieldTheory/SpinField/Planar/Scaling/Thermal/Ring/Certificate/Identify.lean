module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Shape

/-! Two facts used in enlarging the wired ends. Identifying vertices
can only increase their normalized harmonic. Couplings on the resulting
loops cancel exactly, even for the two distinct root variables. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

open MeasureTheory StatisticalMechanics PhaseDiagram XY FixedCenter.Four NonGaussian.Bridge

variable {V I E : Type} [Fintype V] [Fintype I] [Fintype E]

theorem fourier_identify (g : Graph V E) (π : V → I) (a b : V) (j : ℕ) :
    fourier g.charge g.coupling ((evaluation a / evaluation b) ^ j) ≤
    fourier (identify g π).charge g.coupling ((evaluation (π a) / evaluation (π b)) ^ j) := by
  let p := (evaluation a / evaluation b) ^ j
  let q := (evaluation (π a) / evaluation (π b)) ^ j
  have hc : Continuous fun z => (p z : ℂ) := continuous_subtypeVal.comp (map_continuous p)
  have hs := shape_bound g π q hc fun z θ => by
    rw [map_mul, mul_comm, Circle.coe_mul]
    simp only [p, q, ContinuousMonoidHom.pow_apply]
    rfl
  simp only [Circle.norm_coe, integral_const, probReal_univ, one_smul, mul_one] at hs
  have hi := (hc.integrable_of_hasCompactSupport (μ := Word.law g.charge g.coupling)
    (.of_compactSpace _))
  rw [← Word.integral_charge]
  change (∫ z, (p z : ℂ).re ∂Word.law g.charge g.coupling) ≤ _
  exact (Complex.reCLM.integral_comp_comm hi).le.trans ((Complex.re_le_norm _).trans hs)

theorem fourier_loops (q : E → Charge V) {J K : E → ℝ}
    (h : ∀ e, J e ≠ K e → q e = 1) (p : Charge V) :
    fourier q J p = fourier q K p := by
  let c := ∑ e, (J e - K e)
  have hw (z : V → Circle) : angleWeight q J 1 z = Real.exp c * angleWeight q K 1 z := by
    rw [angleWeight, angleWeight, ← Real.exp_add, show c = _ from rfl, ← Finset.sum_add_distrib]
    refine congrArg Real.exp <| Finset.sum_congr rfl fun e _ => ?_
    by_cases he : J e = K e
    · rw [he, sub_self, zero_add]
    · simp [h e he, XY.re]
  simp only [fourier, coefficient, partition, hw, mul_left_comm (re _) (Real.exp c),
    integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Excess
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Both readings can be rescaled before testing the panel.
The prediction index is chosen before the bounded outer reading.
The prediction itself only pays its absolute first-moment tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Collision MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Gap.Report (Test)

theorem symmetric (π : State) (X Y : Observable) :
    Infrared.pairing π X Y = Infrared.pairing π Y X :=
  integral_congr_ae (.of_forall fun _ => mul_comm _ _)

theorem clip_bound {T : ℝ} (hT : 0 < T) (X : Observable) (σ : SpinConfiguration 2) :
    |clipped T X σ| ≤ T :=
  Stress.Fixed.Construction.Trim.clip_bound hT.le _

theorem clip_error {D : ℝ} (_hD : 0 < D) (π : State) (X Y : Observable)
    (hY : ∀ σ, |Y σ| ≤ D) (T : ℝ) :
    |Infrared.pairing π X Y - Infrared.pairing π (clipped T X) Y| ≤
      D * (∫ σ, |X σ - clipped T X σ| ∂π.toMeasure) := by
  rw [Infrared.pairing,Infrared.pairing,← integral_sub (Infrared.integrable_mul π X Y)
    (Infrared.integrable_mul π (clipped T X) Y),← integral_const_mul]
  refine (abs_integral_le_integral_abs ..).trans (integral_mono ?_ ?_ ?_)
  · exact ((Infrared.integrable_mul π X Y).sub (Infrared.integrable_mul π (clipped T X) Y)).abs
  · exact ((X.continuous.sub (clipped T X).continuous).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _
  · intro σ
    dsimp only
    rw [← sub_mul,abs_mul,mul_comm D]
    exact mul_le_mul_of_nonneg_left (hY σ) (abs_nonneg _)

private theorem normalized (X : Observable) {T : ℝ} (hT : 0 < T)
    (hx : ∀ σ, |X σ| ≤ T) : Test (fun σ => X σ / T) 1 := by
  refine ⟨(X.continuous.div_const T).measurable,fun σ => ?_⟩
  rw [abs_div,abs_of_pos hT]
  exact (div_le_one hT).mpr (hx σ)

theorem predict {π : State} {N : ℕ} {W : Fin N → Observable}
    {U V : Finset Site} {ε : ℝ}
    (hp : Panel.Predicts π (fun j σ => W j σ) U V ε)
    {X Z : Observable} {T D : ℝ} (hT : 0 < T) (hD : 0 < D)
    (hx : ∀ σ, |X σ| ≤ T) (hz : ∀ σ, |Z σ| ≤ D)
    (hX : DependsOn X (V : Set Site)) (hZ : DependsOn Z (U : Set Site)) :
    ∃ j : Fin N, |Infrared.pairing π X Z - T * Infrared.pairing π (W j) Z| ≤ T * D * ε := by
  obtain ⟨j,hj⟩ := hp _ (normalized X hT hx) (by
    intro σ τ he
    exact congrArg (· / T) (hX he))
  have he := hj _ (normalized Z hD hz) (by
    intro σ τ he
    exact congrArg (· / D) (hZ he))
  refine ⟨j,le_trans ?_ (mul_le_mul_of_nonneg_left he (mul_pos hT hD).le)⟩
  rw [← abs_of_pos (mul_pos hT hD),← abs_mul,mul_sub,
    ← integral_const_mul,← integral_const_mul,Infrared.pairing,Infrared.pairing,
    ← integral_const_mul]
  apply le_of_eq
  apply congrArg abs
  congr 1
  · exact integral_congr_ae (.of_forall fun σ => by field_simp)
  · exact integral_congr_ae (.of_forall fun σ => by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

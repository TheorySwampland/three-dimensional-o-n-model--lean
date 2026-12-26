module

public import ONModel3D.StatisticalMechanics.Cylinder.Bias.Weight

/-! Control total variation by the two radial first moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Bias

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (total fieldLaw fieldFactor fieldFactor_pos)
open Shape (Phi Phi_pos radialError)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]
  {β h m ρ C : ℝ} {F : PeriodicConfig N T → ℝ}

theorem deviation {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {w b : X → ℝ} (hw : Integrable w ν) (hb : Integrable b ν) (hu : ∫ z, w z ∂ν = 1)
    (hb₀ : ∀ z, 0 ≤ b z) (h : ∀ z, 1 - w z ≤ b z) :
    (∫ z, |w z - 1| ∂ν) ≤ 2 * ∫ z, b z ∂ν := by
  have hi : Integrable (fun x => w x - 1) ν := hw.sub (integrable_const (1 : ℝ))
  have hh (z : X) : |w z - 1| ≤ w z - 1 + 2 * b z := by
    have hh := h z
    have h₀ := hb₀ z
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine (integral_mono hi.abs (hi.fun_add (hb.const_mul 2)) hh).trans_eq ?_
  rw [integral_add hi (hb.const_mul 2), integral_sub hw (integrable_const _), hu,
    integral_const, probReal_univ, one_smul, sub_self, zero_add, integral_const_mul]

omit [AddCommGroup T] in
theorem radial_nonneg (ν : Measure (PeriodicConfig N T)) (m : ℝ) : 0 ≤ radialError ν m :=
  integral_nonneg fun _ => abs_nonneg _

theorem cost (N : ℕ+) (β : ℝ) (q : Site →+ T) (h : ℝ) (hm : 0 < m) :
    (∫ σ, |weight N β q h σ - 1| ∂(torusLaw N β q).toMeasure) ≤
      2 * (|h * Fintype.card T| / m *
        (radialError (fieldLaw β q (0 : Fin N) h).toMeasure m +
          radialError (torusLaw N β q).toMeasure m)) := by
  have hw := FixedCenter.Large.Charge.integrable_of_continuous (torusLaw N β q).toMeasure
    (continuous_weight N β q h)
  have hz := FixedCenter.Large.Charge.integrable_of_continuous (torusLaw N β q).toMeasure
    (((continuous_torusMean N T).norm.pow 2).sub (continuous_const (y := m^2))).abs
  let a := radialError (fieldLaw β q (0 : Fin N) h).toMeasure m
  have ha : 0 ≤ a := radial_nonneg _ _
  have hb := ((integrable_const a).fun_add hz).const_mul (|h * Fintype.card T| / m)
  refine (deviation hw hb (integral_weight _ _ _ _) (fun σ => ?_) (one_sub β q h hm)).trans_eq ?_
  · positivity
  rw [integral_const_mul, integral_add (integrable_const a) hz, integral_const,
    probReal_univ, one_smul]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Bias
end

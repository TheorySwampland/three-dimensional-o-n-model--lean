module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Factorial

/-! The factorial estimate as a real integral, with a common
constant for all orders. It also applies to arbitrary vector-valued
integrands dominated by the same final spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open MeasureTheory Module
open scoped Classical ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {ν : Measure E} {c C U : ℝ} {n : ℕ}

def value (c : ℝ) (x : Fin n → E) := if Legal c ∅ x then price (finish ∅ x) else 0

omit [MeasurableSpace E] in
theorem value_nonneg (c : ℝ) (x : Fin n → E) : 0 ≤ value c x := by
  unfold value
  split
  · exact (price_pos _).le
  exact le_rfl

theorem measurable_value [BorelSpace E] [SecondCountableTopology E] (c : ℝ) (n : ℕ) :
    Measurable (value (E := E) (n := n) c) :=
  (price_measurable n).ite (legal_measurable c n) measurable_const

structure Control (ν : Measure E) (c C : ℝ) : Prop where
  positive : 0 < C
  integrable : ∀ n : ℕ, Integrable (value c) (law ν n)
  bound : ∀ n : ℕ, (∫ x, value c x ∂law ν n) ≤ C^n * (n.factorial:ℝ)

theorem control [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] [IsFiniteMeasure ν] (hd : finrank ℝ E = 3)
    (hm : ν ≤ μ) (hc : 0 < c) (hu : c ≤ 1) : ∃ C, Control ν c C := by
  obtain ⟨C,hC,h⟩ := factorial hd hm hc hu
  have he (n : ℕ) : (∫⁻ x, ENNReal.ofReal (value c x) ∂law ν n) ≤
      ENNReal.ofReal (C^n * n.factorial) := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (h n)
    unfold value table
    split <;> simp
  have hi (n : ℕ) : Integrable (value c) (law ν n) := by
    refine ⟨(measurable_value c n).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall (value_nonneg c))]
    exact (he n).trans_lt ENNReal.ofReal_lt_top
  refine ⟨C,hC,hi,fun n => ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C^n * (n.factorial:ℝ))).mp
  rw [ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (value_nonneg c))]
  exact he n

theorem Control.estimate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Control ν c C) (hU : 0 ≤ U) {g : (Fin n → E) → F}
    (hg : AEStronglyMeasurable g (law ν n))
    (hb : ∀ᵐ x ∂law ν n, ‖g x‖ ≤ U * value c x) :
    Integrable g (law ν n) ∧ ‖∫ x, g x ∂law ν n‖ ≤ U * (C^n * n.factorial) := by
  have hu := (h.integrable n).const_mul U
  have hi := hu.mono' hg hb
  refine ⟨hi,(norm_integral_le_integral_norm g).trans
    ((integral_mono_ae hi.norm hu hb).trans ?_)⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.bound n) hU

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

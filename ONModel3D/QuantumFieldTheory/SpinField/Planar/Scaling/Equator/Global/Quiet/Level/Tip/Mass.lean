module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Difference
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Latitude
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Integrating the last charge as an extended nonnegative function
retains both finiteness and the bound needed for a weighted test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open MeasureTheory Real Set
open Loop (Weight patch)
open Loop.Ratio (radius)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H} {η : ℝ × ℝ → ℝ} {B ε : ℝ} {n : ℕ}

def meter (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (h : ℝ) : ℝ × ℝ → ℝ≥0∞ :=
  patch.indicator fun z => terminalCharge ξ (placed M (orbit z)) (radius z) h

def mass (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, meter ξ M h z

theorem mass_eq (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (h : ℝ) :
    mass ξ M h = ∫⁻ z in patch, terminalCharge ξ (placed M (orbit z)) (radius z) h :=
  lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet patch) _

variable [TopologicalSpace.SeparableSpace H]

theorem measurable_meter (hξ : ‖ξ‖ = 1) (hM : Seamless M) (h : ℝ) :
    Measurable (meter ξ M h) := by
  have hp : MeasurableSet patch := measurableSet_Ioo.prod measurableSet_Ioo
  apply measurable_of_restrict_of_restrict_compl hp
  · have he : patch.domRestrict (meter ξ M h) =
        fun z : patch => terminalCharge ξ (placed M (orbit z)) (radius z) h := by
      funext z
      rw [domRestrict_apply,meter,indicator_of_mem z.property]
    rw [he]
    exact Read.measurable_placed hξ hM (fun z => crossed (ratio_mem z.property) ..)
      (Read.moving_arc ..) (Read.moving_arc ..)
  have he : patchᶜ.domRestrict (meter ξ M h) = fun _ => 0 := by
    funext z
    rw [domRestrict_apply,meter,indicator_of_notMem z.property]
  rw [he]
  exact measurable_const

theorem Priced.of_mass (hξ : ‖ξ‖ = 1) (hM : Seamless M) (hw : Weight η)
    (hB : 0 ≤ B) (hb : ∀ z, |η z| ≤ B) (hn : 0 < n) (hε : 0 ≤ ε)
    (h : mass ξ M (Loop.arc n) ≤ ENNReal.ofReal (Loop.arc n * ε)) : Priced ξ M η n (B * ε) := by
  let c := meter ξ M (Loop.arc n)
  let b := fun z => (c z).toReal / Loop.arc n
  have hp := Loop.Lattice.angle_pos hn
  have hm : Measurable c := measurable_meter hξ hM _
  have hf : (∫⁻ z, c z) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have ht := ae_lt_top hm hf
  have hi : Integrable b := (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf).div_const _
  have h₀ : 0 ≤ b := fun z => div_nonneg ENNReal.toReal_nonneg hp.le
  have h₁ (z : ℝ × ℝ) : ‖η z * b z‖ ≤ B * b z := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (h₀ z)]
    exact mul_le_mul_of_nonneg_right (hb z) (h₀ z)
  have h₂ := hi.const_mul B
  have h₃ : Integrable fun z => η z * b z :=
    h₂.mono' (hw.smooth.continuous.measurable.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (.of_forall h₁)
  refine ⟨b,h₀,h₃,(integral_mono h₃ h₂ (fun z => (le_abs_self _).trans (h₁ z))).trans ?_,?_⟩
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hB
    unfold b
    rw [integral_div,integral_toReal hm.aemeasurable ht,div_le_iff₀ hp,mul_comm ε]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hp.le hε))
  filter_upwards [ht] with z hz hp'
  have he : terminalCharge ξ (placed M (orbit z)) (radius z) (Loop.arc n) = c z :=
    by unfold c meter; rw [indicator_of_mem hp']
  rw [he,show Loop.arc n * b z = (c z).toReal from mul_div_cancel₀ _ hp.ne',
    ENNReal.ofReal_toReal hz.ne]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end

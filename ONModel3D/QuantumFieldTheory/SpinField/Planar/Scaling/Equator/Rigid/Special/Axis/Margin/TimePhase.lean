module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Spectrum
import Mathlib.MeasureTheory.Function.Holder

/-! Real time translation as a phase isometry on the joint spectrum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open MeasureTheory Filter
open Critical.Rotation (EnergyPoint)

variable {σ : Measure EnergyPoint}

@[expose] def timePhaseSymbol (a : ℝ) (z : EnergyPoint) : ℂ :=
  Complex.exp (Complex.I * (a : ℂ) * (z.1 : ℂ))

theorem norm_timePhaseSymbol (a : ℝ) (z : EnergyPoint) : ‖timePhaseSymbol a z‖ = 1 := by
  simp [timePhaseSymbol, Complex.norm_exp]

private theorem timePhaseSymbol_mem (a : ℝ) : MemLp (timePhaseSymbol a) ⊤ σ :=
  memLp_top_of_bound (by unfold timePhaseSymbol; fun_prop) 1
    (.of_forall fun z => (norm_timePhaseSymbol a z).le)

private def phaseMul (a : ℝ) : Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL σ ⊤ 2 2 ((timePhaseSymbol_mem a).toLp _)

private theorem phaseMul_ae (a : ℝ) (X : Lp ℂ 2 σ) :
    ⇑(phaseMul a X) =ᵐ[σ] fun z => timePhaseSymbol a z * X z := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((timePhaseSymbol_mem a).toLp _) X, (timePhaseSymbol_mem a).coeFn_toLp] with z hz he
  exact hz.trans (by rw [he]; rfl)

def timePhase (a : ℝ) : Lp ℂ 2 σ →ₗᵢ[ℂ] Lp ℂ 2 σ where
  toLinearMap := (phaseMul a).toLinearMap
  norm_map' X := by
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [phaseMul_ae a X] with z hz
    change ‖phaseMul a X z‖ = ‖X z‖
    rw [hz, norm_mul, norm_timePhaseSymbol, one_mul]

theorem timePhase_apply (a : ℝ) (X : Lp ℂ 2 σ) :
    ⇑(timePhase a X) =ᵐ[σ] fun z => timePhaseSymbol a z * X z := phaseMul_ae a X

theorem timePhase_memLp_iff (a : ℝ) {F : EnergyPoint → ℂ} :
    MemLp (fun z => timePhaseSymbol a z * F z) 2 σ ↔ MemLp F 2 σ := by
  have hinv (z : EnergyPoint) : timePhaseSymbol (-a) z * timePhaseSymbol a z = 1 := by
    simp [timePhaseSymbol, ← Complex.exp_add, mul_neg]
  constructor
  · intro hf
    refine (memLp_congr_ae (.of_forall fun z => ?_)).mp ((timePhaseSymbol_mem (-a)).mul hf)
    change timePhaseSymbol (-a) z * (timePhaseSymbol a z * F z) = F z
    rw [← mul_assoc, hinv, one_mul]
  · intro hf
    exact (timePhaseSymbol_mem a).mul hf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

@[expose] def shiftedEmbedding (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (a : ℝ) : Lp ℂ 2 σ →ₗᵢ[ℂ] E :=
  J.comp (timePhase a)

theorem vectorSpectrum_timePhase (a : ℝ) (X : Lp ℂ 2 σ) :
    vectorSpectrum (timePhase a X) = vectorSpectrum X := by
  apply FiniteMeasure.toMeasure_injective
  change σ.withDensity (fun z => ENNReal.ofReal (‖timePhase a X z‖ ^ 2)) =
    σ.withDensity (fun z => ENNReal.ofReal (‖X z‖ ^ 2))
  apply withDensity_congr_ae
  filter_upwards [timePhase_apply a X] with z hz
  rw [hz, norm_mul, norm_timePhaseSymbol, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Wave
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder

/-! Phase multiplication and measure-preserving pullback on the joint spectral space. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open MeasureTheory Filter
open Critical.Rotation (EnergyPoint)

variable {σ : Measure EnergyPoint}

private theorem wave_mem {a : EnergyPoint → ℝ} (ha : Continuous a) : MemLp (Boost.wave ∘ a) ⊤ σ := by
  refine memLp_top_of_bound ?_ 1 (.of_forall fun z => (Boost.unit (a z)).le)
  apply Continuous.aestronglyMeasurable
  change Continuous (fun z => Boost.wave (a z))
  unfold Boost.wave
  fun_prop

private def waveMul {a : EnergyPoint → ℝ} (ha : Continuous a) : Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL σ ⊤ 2 2 ((wave_mem ha).toLp _)

private theorem waveMul_apply {a : EnergyPoint → ℝ} (ha : Continuous a) (X : Lp ℂ 2 σ) :
    ⇑(waveMul ha X) =ᵐ[σ] fun z => Boost.wave (a z) * X z := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((wave_mem ha).toLp _) X, (wave_mem ha).coeFn_toLp] with z hx hz
  exact hx.trans (by rw [hz]; rfl)

def phase (a : EnergyPoint → ℝ) (ha : Continuous a) : Lp ℂ 2 σ →ₗᵢ[ℂ] Lp ℂ 2 σ where
  toLinearMap := (waveMul ha).toLinearMap
  norm_map' X := by
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [waveMul_apply ha X] with z hz
    change ‖waveMul ha X z‖ = ‖X z‖
    rw [hz, norm_mul, Boost.unit, one_mul]

theorem phase_apply (a : EnergyPoint → ℝ) (ha : Continuous a) (X : Lp ℂ 2 σ) :
    ⇑(phase a ha X) =ᵐ[σ] fun z => Boost.wave (a z) * X z := waveMul_apply ha X

theorem phase_leftInverse (a : EnergyPoint → ℝ) (ha : Continuous a) :
    Function.LeftInverse (phase (σ := σ) (fun z => -a z) ha.neg) (phase a ha) := by
  intro X
  apply Lp.ext
  filter_upwards [phase_apply (fun z => -a z) ha.neg (phase a ha X), phase_apply a ha X] with z h₁ h₂
  rw [h₁, h₂, ← mul_assoc, ← Boost.wave_add, neg_add_cancel]
  simp [Boost.wave]

theorem phase_rightInverse (a : EnergyPoint → ℝ) (ha : Continuous a) :
    Function.RightInverse (phase (σ := σ) (fun z => -a z) ha.neg) (phase a ha) := by
  intro X
  apply Lp.ext
  filter_upwards [phase_apply a ha (phase (fun z => -a z) ha.neg X), phase_apply (fun z => -a z) ha.neg X]
    with z h₁ h₂
  rw [h₁, h₂, ← mul_assoc, ← Boost.wave_add, add_neg_cancel]
  simp [Boost.wave]

def pullback {P : EnergyPoint → EnergyPoint} (hP : MeasurePreserving P σ σ) :
    Lp ℂ 2 σ →ₗᵢ[ℂ] Lp ℂ 2 σ := Lp.compMeasurePreservingₗᵢ ℂ P hP

theorem pullback_apply {P : EnergyPoint → EnergyPoint} (hP : MeasurePreserving P σ σ)
    (X : Lp ℂ 2 σ) : ⇑(pullback hP X) =ᵐ[σ] fun z => X (P z) :=
  Lp.coeFn_compMeasurePreserving X hP

theorem pullback_leftInverse {P Q : EnergyPoint → EnergyPoint} (hP : MeasurePreserving P σ σ)
    (hQ : MeasurePreserving Q σ σ) (h : Function.RightInverse Q P) :
    Function.LeftInverse (pullback hQ) (pullback hP) := by
  intro X
  apply Lp.ext
  filter_upwards [pullback_apply hQ (pullback hP X),
    hQ.quasiMeasurePreserving.ae_eq_comp (pullback_apply hP X)] with z hz he
  exact hz.trans (he.trans (congrArg X (h z)))

theorem pullback_rightInverse {P Q : EnergyPoint → EnergyPoint} (hP : MeasurePreserving P σ σ)
    (hQ : MeasurePreserving Q σ σ) (h : Function.LeftInverse Q P) :
    Function.RightInverse (pullback hQ) (pullback hP) := pullback_leftInverse hQ hP h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end

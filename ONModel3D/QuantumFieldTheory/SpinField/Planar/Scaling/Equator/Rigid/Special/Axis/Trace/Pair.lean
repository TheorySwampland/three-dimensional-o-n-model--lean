module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Pair
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Test a spacetime vector after spatial smoothing. The second
spectral vector supplies absolute integrability before Fubini. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open MeasureTheory Filter
open Critical.Rotation (EnergyPoint)
open Turn (Event origin)
open scoped InnerProductSpace ComplexConjugate

variable {σ : Measure EnergyPoint} [SigmaFinite σ] {f : Event → ℝ}

theorem pair (hf : Integrable f) (y x : Lp ℂ 2 σ) :
    (∫ z, x z * conj (y z) * Reading.read f z ∂σ) =
      ∫ p : Event, (f p : ℂ) * ⟪y,shift p x⟫_ℂ := by
  let g (z : EnergyPoint) (p : Event) := x z * conj (y z) * (f p : ℂ) *
    Boost.wave (origin p z)
  have hxy : Integrable (fun z => x z * conj (y z)) σ := by
    simpa only [RCLike.inner_apply] using L2.integrable_inner (𝕜 := ℂ) y x
  have hi : Integrable (Function.uncurry g) (σ.prod volume) :=
    Boost.wave_integrable (hxy.mul_prod hf.ofReal) Boost.measurable_initial
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only [Reading.read,Reading.source]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => (mul_assoc _ _ _).symm)
  · refine integral_congr_ae (.of_forall fun p => ?_)
    dsimp only
    rw [L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [shift_apply p x] with z hz
    rw [hz,RCLike.inner_apply]
    unfold g
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

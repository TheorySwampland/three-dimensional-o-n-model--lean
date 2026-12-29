module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Physical
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! The spectral pullback of a spacetime window gives the diagonal
boost coefficient in the physical Hilbert space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost

open MeasureTheory Vacuum UniqueCFT.Modular.Inclusion
open Critical.Rotation (EnergyPoint)
open scoped ComplexConjugate

variable {σ : Measure EnergyPoint} [SigmaFinite σ] {X : EnergyPoint → ℂ} {w : Event → ℝ}

theorem coefficient_eq (hx : Integrable X σ) (hw : Integrable w) (t θ s : ℝ) :
    coefficient σ X w t θ s =
      ∫ z, conj (X z) * (∫ p, (w p:ℂ) * wave (Turn.phase θ t s p z)) ∂σ := by
  have hm : Measurable (fun p : Sample => Turn.phase θ t s p.2 p.1) := by
    simp_rw [Turn.phase_eq]
    exact (measurable_initial.add ((measurable_odd θ t).const_mul _)).add
      ((measurable_even θ t).const_mul _)
  rw [coefficient,integral_prod _ (wave_integrable (amplitude_integrable hx hw) hm)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun p => mul_assoc _ _ _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E}

theorem diagonal_eq (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (hx : Integrable X σ) (hw : Integrable w)
    {u v : Lp ℂ 2 σ} {t θ s : ℝ} (hu : ⇑u =ᵐ[σ] X)
    (hv : ⇑v =ᵐ[σ] fun z => ∫ p, (w p:ℂ) * wave (Turn.phase θ t s p z))
    (hB : boostAt Ω M (Real.exp s) (J u) = J v) :
    diagonal Ω M (J u) s = coefficient σ X w t θ s := by
  rw [diagonal,hB,LinearIsometry.inner_map_map,L2.inner_def,coefficient_eq hx hw]
  apply integral_congr_ae
  filter_upwards [hu,hv] with z h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost

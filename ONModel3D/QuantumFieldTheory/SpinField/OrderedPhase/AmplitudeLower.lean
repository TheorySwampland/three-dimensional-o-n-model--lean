module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.TransverseLower
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPointPole
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! A transverse Laplacian probe reads off the amplitude without any
nondegeneracy assumption on the law. In two or more components the
Ward bound therefore fixes the lower end of the amplitude interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Critical (RealTest)

variable {N : ℕ+} {β m α γ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {e : Spin N} {μ : FieldLaw N} {R : ℕ → Scale}

theorem integral_transverseKernel_direction (e : Spin N) (b c : SpinSpace N)
    (f g : RealTest) (hf : HasCompactSupport (⇑f)) :
    (∫ p, transverseKernel e (directionTest b (negativeLaplace f)) (directionTest c g) p) =
      ⟪transverse e b,transverse e c⟫_ℝ * ∫ x, f x * g x := by
  rw [← integral_negativeLaplace_newton_pair f g hf,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [transverseKernel_eq,transverseTest_apply,transverseTest_apply,
    directionTest_apply,directionTest_apply,map_smul,map_smul,
    real_inner_smul_left,real_inner_smul_right]
  ring

theorem IsTransverseFreeField.direction_energy (h : IsTransverseFreeField e α μ)
    (b : SpinSpace N) (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    (∫ ω, (ω (directionTest b (negativeLaplace f)))^2 ∂μ.toMeasure) =
      α * (‖transverse e b‖ ^ 2 * gradientEnergy f) := by
  simp only [sq]
  rw [(h.2 _ _).2,integral_transverseKernel_direction e b b f _ hf,
    integral_mul_negativeLaplace,real_inner_self_eq_norm_sq,sq]

theorem exists_energy_probe :
    ∃ f : RealTest, HasCompactSupport (⇑f) ∧ 0 < gradientEnergy f :=
  ⟨Critical.plateau,Critical.plateauBump.hasCompactSupport,gradientEnergy_pos Critical.plateau_ne_zero⟩

theorem IsTransverseFreeField.amplitude_unique (h : IsTransverseFreeField e α μ)
    (hg : IsTransverseFreeField e γ μ) (hN : 2 ≤ N.val) : α = γ := by
  obtain ⟨b,hb,he⟩ := exists_unit_transverse hN e
  obtain ⟨f,hf,hp⟩ := exists_energy_probe
  have hx := (h.direction_energy b f hf).symm.trans (hg.direction_energy b f hf)
  rw [he,hb,one_pow,one_mul] at hx
  exact mul_right_cancel₀ hp.ne' hx

theorem amplitude_lower (hN : 2 ≤ N.val) (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hβ : 0 ≤ β) (hmag : magnetization ν = m • e.val) (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (m • e.val) (R n))) μ)
    (h : IsTransverseFreeField e α μ) : m^2 ≤ β * α := by
  obtain ⟨b,hb,he⟩ := exists_unit_transverse hN e
  obtain ⟨f,hf,hp⟩ := exists_energy_probe
  have hx := ward_laplace_lower ht hg hβ hmag hR hl b f hf
  rw [h.direction_energy b f hf,he,hb,one_pow,one_mul,mul_one,← mul_assoc] at hx
  exact (mul_le_mul_iff_left₀ hp).mp hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end

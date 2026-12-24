module

public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Linear
public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MaximalLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.ProbeProfile

/-! Every pair of spin components of a stationary state with maximal
magnetization has a regular symbol of Newton type. One component uses its
spectral density. Site inversion makes the two-component kernel symmetric,
so polarization gives the remaining pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open MeasureTheory
open scoped InnerProductSpace
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.OrderedPhase QuantumFieldTheory.SpinField.OrderedPhase.Spectral

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem exists_probe_symbol (hr : IsReflectionPositiveState ν.toMeasure)
    (b : SpinSpace N) : ∃ F, HasSymbol (spinKernel ν b b) 0 F ∧ IsScaleRegular 1 F := by
  change ∃ F, HasSymbol (corr ν (probe ν b)) 0 F ∧ IsScaleRegular 1 F
  rcases (mass_nonneg ν b).eq_or_lt with h | h
  · rw [corr_probe_zero h.symm]
    exact ⟨0,hasSymbol_zero,isScaleRegular_zero⟩
  · have ha := normalized_unitProbe h
    obtain ⟨ρ,hρ,_⟩ := exists_unique_spectral_measure hr.stationary ha
    obtain ⟨F,hF,hs⟩ := Spin.exists_symbol (regularInput_of_reflection hr ha hρ)
    rw [corr_probe_eq h]
    exact ⟨_,hF.const_mul (mass ν b),hs.const_mul _⟩

private theorem kernel_continuous (u v : SpinSpace N) (x y : Site) :
    Continuous fun σ : SpinConfiguration N => probe ν u (σ x) * probe ν v (σ y) :=
  ((probe ν u).continuous.comp (continuous_apply x)).mul
    ((probe ν v).continuous.comp (continuous_apply y))

/-- Inversion about the midpoint of two sites exchanges the two components. -/
theorem spinKernel_symm (hr : IsReflectionPositiveState ν.toMeasure) (u v : SpinSpace N)
    (x : Site) : spinKernel ν v u x = spinKernel ν u v x := by
  have hm := (hr.cubic 1 (fun _ => -1) (fun _ => .inr rfl)).comp (hr.stationary x)
  have h := integral_map hm.aemeasurable (kernel_continuous (ν := ν) v u 0 x).aestronglyMeasurable
  rw [hm.map_eq] at h
  refine h.trans (integral_congr_ae (.of_forall fun σ => ?_))
  have h₀ : x + (fun i => -1 * (0 : Site) i) = x := by
    funext i
    simp
  have hx : x + (fun i => -1 * x i) = 0 := by
    funext i
    simp
  change probe ν v (σ (x + fun i => -1 * (0 : Site) i)) *
    probe ν u (σ (x + fun i => -1 * x i)) = probe ν u (σ 0) * probe ν v (σ x)
  rw [h₀,hx,mul_comm]

/-- The kernel of two components is a polarization of diagonal kernels. -/
theorem spinKernel_polarize (hr : IsReflectionPositiveState ν.toMeasure) (u v : SpinSpace N) :
    spinKernel ν u v = fun x => (1/2) * spinKernel ν (u + v) (u + v) x +
      ((-1/2) * spinKernel ν u u x + (-1/2) * spinKernel ν v v x) := by
  funext x
  have hi (a b : SpinSpace N) : Integrable (fun σ : SpinConfiguration N =>
      ⟪a,(σ 0).val - magnetization ν⟫_ℝ * ⟪b,(σ x).val - magnetization ν⟫_ℝ) ν.toMeasure :=
    (kernel_continuous (ν := ν) a b 0 x).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : spinKernel ν (u + v) (u + v) x = spinKernel ν u u x + spinKernel ν u v x +
      (spinKernel ν v u x + spinKernel ν v v x) := by
    simp only [spinKernel]
    rw [← integral_add (hi u u) (hi u v),← integral_add (hi v u) (hi v v)]
    refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_))
      (integral_add ((hi u u).add (hi u v)) ((hi v u).add (hi v v)))
    simp only [inner_add_left]
    ring
  rw [he,spinKernel_symm hr]
  ring

/-- Reflection positivity alone provides regular symbols for all component pairs. -/
theorem hasSpinSymbols_of_reflectionPositive (hr : IsReflectionPositiveState ν.toMeasure) :
    HasSpinSymbols ν := by
  intro u v
  obtain ⟨F,hF,hF'⟩ := exists_probe_symbol hr (u + v)
  obtain ⟨G,hG,hG'⟩ := exists_probe_symbol hr u
  obtain ⟨H,hH,hH'⟩ := exists_probe_symbol hr v
  rw [spinKernel_polarize hr]
  exact ⟨_,(hF.const_mul (1/2)).add ((hG.const_mul (-1/2)).add (hH.const_mul (-1/2))),
    (hF'.const_mul _).add ((hG'.const_mul _).add (hH'.const_mul _))⟩

/-- The spin spectrum of a homogeneous phase is regular at every small scale. -/
theorem hasSpinSymbols (hβ : 0 < β) (hν : IsPhase β ν) : HasSpinSymbols ν :=
  hasSpinSymbols_of_reflectionPositive
    (reflectionPositive_of_maximal hβ hν.stationary hν.gibbs hν.length)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end

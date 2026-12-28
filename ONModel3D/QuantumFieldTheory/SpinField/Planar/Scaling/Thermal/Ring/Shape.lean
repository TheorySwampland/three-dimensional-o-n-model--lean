module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Graph
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Absolute

/-! The two endpoint shapes of `temperature/wire.md`. Integrate the
root rotations first on every orbit, then average over the original
angles. Haar invariance avoids choosing a version of a conditional law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring

open MeasureTheory StatisticalMechanics PhaseDiagram XY FixedCenter.Four NonGaussian.Bridge

variable {V I E : Type}

/-- Identify vertices in each fibre, preserving every coupling. Edges
inside a fibre become constant terms of the aligned interaction. -/
def identify (g : Graph V E) (π : V → I) : Graph I E where
  left := π ∘ g.left
  right := π ∘ g.right
  coupling := g.coupling
  nonneg := g.nonneg

variable [Fintype V] [Fintype I] [Fintype E]

/-- Compare an arbitrary phase table with the aligned table while
keeping the original phase-dependent partition function. -/
theorem phase_bound (χ : E → Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e)
    (v : E → Circle) (p : Charge I) :
    ‖Word.constant χ A v p‖ ≤ fourier χ A p * partition χ A v := by
  let w := Word.align (Word.constant χ A v p)
  have he : (Word.constant χ A v p * (w : ℂ)).re = ‖Word.constant χ A v p‖ := by
    rw [show w = _ from rfl, Word.mul_align, Complex.ofReal_re]
  rw [← he, Word.real_constant, fourier_eq]
  exact mul_le_mul_of_nonneg_right (comparison χ hA (fun _ => le_rfl) v p w)
    (XY.partition_pos _ _ _).le

variable (g : Graph V E) (π : V → I)

omit [Fintype V] [Fintype I] in
private theorem weight (z : V → Circle) (θ : I → Circle) :
    angleWeight g.charge g.coupling 1 ((θ ∘ π) * z) =
      angleWeight (identify g π).charge g.coupling (fun e => g.charge e z) θ := by
  simp only [angleWeight, Pi.one_apply, mul_one, map_mul]
  rfl

omit [Fintype V] in
/-- A bound at each shape, with all fibre rotations still to be integrated. -/
theorem orbit_bound {F : (V → Circle) → ℂ} (p : Charge I)
    (hF : ∀ z (θ : I → Circle), F ((θ ∘ π) * z) = F z * (p θ : ℂ))
    (z : V → Circle) :
    ‖∫ θ, F ((θ ∘ π) * z) *
      (angleWeight g.charge g.coupling 1 ((θ ∘ π) * z) : ℂ) ∂product I‖ ≤
      fourier (identify g π).charge g.coupling p *
        ∫ θ, ‖F ((θ ∘ π) * z)‖ *
          angleWeight g.charge g.coupling 1 ((θ ∘ π) * z) ∂product I := by
  simp only [hF, weight, norm_mul, Circle.norm_coe, mul_one, mul_assoc, integral_const_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (phase_bound (identify g π).charge g.nonneg (fun e => g.charge e z) p) (norm_nonneg _)

private theorem integrable_orbit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : (V → Circle) → X} (hH : Continuous H) :
    Integrable (Function.uncurry fun z (θ : I → Circle) => H ((θ ∘ π) * z))
      ((product V).prod (product I)) := by
  have hc : Continuous (fun p : (V → Circle) × (I → Circle) => (p.2 ∘ π) * p.1) :=
    continuous_pi fun x => ((continuous_apply (π x)).comp continuous_snd).mul
      ((continuous_apply x).comp continuous_fst)
  exact (hH.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem integral_orbit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {H : (V → Circle) → X} (hH : Continuous H) :
    (∫ z, ∫ θ, H ((θ ∘ π) * z) ∂product I ∂product V) = ∫ z, H z ∂product V := by
  rw [integral_integral_swap (integrable_orbit π hH)]
  simp only [integral_mul_left_eq_self, integral_const, probReal_univ, one_smul]

private theorem integral_law_complex (F : (V → Circle) → ℂ) :
    (∫ z, F z ∂Word.law g.charge g.coupling) =
      (∫ z, F z * (angleWeight g.charge g.coupling 1 z : ℂ) ∂product V) /
        (partition g.charge g.coupling 1 : ℂ) := by
  rw [Word.law, integral_tilted, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (angleWeight g.charge g.coupling 1 z / partition g.charge g.coupling 1) • F z = _
  rw [Complex.real_smul, Complex.ofReal_div, div_mul_eq_mul_div, mul_comm]

/-- A continuous observable of prescribed fibre character is controlled
by that character on the identified graph. Its absolute value is still
averaged in the original graph. -/
theorem shape_bound {F : (V → Circle) → ℂ} (p : Charge I) (hc : Continuous F)
    (hF : ∀ z (θ : I → Circle), F ((θ ∘ π) * z) = F z * (p θ : ℂ)) :
    ‖∫ z, F z ∂Word.law g.charge g.coupling‖ ≤
      fourier (identify g π).charge g.coupling p * ∫ z, ‖F z‖ ∂Word.law g.charge g.coupling := by
  have hw := continuous_angleWeight g.charge g.coupling 1
  have hz := partition_pos g.charge g.coupling 1
  rw [integral_law_complex, Word.integral_law, angleAverage, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hz]
  have h₁ : Continuous fun z => F z * (angleWeight g.charge g.coupling 1 z : ℂ) :=
    hc.mul (Complex.continuous_ofReal.comp hw)
  have h₂ : Continuous fun z => ‖F z‖ * angleWeight g.charge g.coupling 1 z := hc.norm.mul hw
  rw [← integral_orbit π h₁, ← integral_orbit π h₂, ← integral_const_mul]
  exact norm_integral_le_of_norm_le
    ((integrable_orbit π h₂).integral_prod_left.const_mul _)
    (ae_of_all _ (orbit_bound g π p hF))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring

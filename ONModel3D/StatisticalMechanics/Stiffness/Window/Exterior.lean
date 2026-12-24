module

public import ONModel3D.StatisticalMechanics.Stiffness.Window.Load
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusDLR

/-! The resampling identity in the presence of an additional energy. A part of
the energy which does not read the region has no effect, and a part bounded by
`δ` changes the identity by at most `2 (exp δ - 1)` times the size of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window

open Filter MeasureTheory PhaseDiagram

variable {N : ℕ+} {β : ℝ} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}
  {Λ S : Finset Site}

/-- The difference between a cylinder function and its conditional mean. -/
def defect (β : ℝ) (Λ : Finset Site) (F : C(Pattern N S, ℝ)) : C(SpinConfiguration N, ℝ) :=
  ⟨fun σ => observe F σ - resample β Λ (observe F) σ,
    (observe F).continuous.sub (continuous_resample β Λ (observe F))⟩

theorem abs_defect_le (β : ℝ) (Λ : Finset Site) (F : C(Pattern N S, ℝ))
    (σ : SpinConfiguration N) : |defect β Λ F σ| ≤ 2 * ‖observe F‖ := by
  have h1 : |observe F σ| ≤ ‖observe F‖ := (observe F).norm_coe_le_norm σ
  have h2 : |resample β Λ (observe F) σ| ≤ ‖observe F‖ := by
    rw [resample, ← integral_patternLaw, ← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const
      (μ := (patternLaw β Λ fun x => (σ x).val).toMeasure)
      (f := fun η => observe F (fillRegion Λ σ η))
      (Eventually.of_forall fun η => (observe F).norm_coe_le_norm _)
  exact (abs_sub _ _).trans (by linarith)

/-- An energy which does not read the region preserves the resampling identity. -/
theorem integral_defect_exterior (hp : Set.InjOn p (↑(neighborhood Λ ∪ S) : Set Site))
    (F : C(Pattern N S, ℝ)) {O : PeriodicConfig N T → ℝ} (hO : Continuous O)
    (ho : DependsOn O (p '' (Λ : Set Site))ᶜ) :
    (∫ η, defect β Λ F (extendPeriod p η) * Real.exp (O η) ∂(torusLaw N β p).toMeasure) = 0 := by
  have hc := ((defect β Λ F).continuous.comp (continuous_extendPeriod N p)).mul hO.rexp
  rw [integral_torusLaw]
  refine div_eq_zero_iff.mpr (.inl ?_)
  have hn : Set.InjOn p (neighborhood Λ : Set Site) := hp.mono Finset.subset_union_left
  let j := patchEmbedding p Λ (hn.mono (subset_neighborhood Λ))
  refine integral_spinProduct_zero_of_overwrite j ((hc.mul
    (continuous_torusWeight N β p)).integrable_of_hasCompactSupport (.of_compactSpace _)) fun σ => ?_
  obtain ⟨c, hc⟩ := factor_torusWeight β hn σ
  have he (η : Pattern N Λ) : defect β Λ F (extendPeriod p (overwrite j σ η)) =
      defect β Λ F (fillRegion Λ (extendPeriod p σ) η) := overwrite_local_identity β hp F σ η
  have hx (η : Pattern N Λ) : O (overwrite j σ η) = O σ := ho fun t ht =>
    overwrite_outside j σ η fun ⟨i, hi⟩ => ht ⟨i.val, i.property, hi⟩
  have hz := congrArg (· * (Real.exp (O σ) * c))
    (integral_centered β Λ (observe F) (extendPeriod p σ))
  rw [zero_mul, ← integral_mul_const] at hz
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun η => ?_)) hz
  change defect β Λ F (extendPeriod p (overwrite j σ η)) * Real.exp (O (overwrite j σ η)) *
    torusWeight β p (overwrite j σ η) = _
  rw [he, hx, hc η]
  change defect β Λ F _ * _ * _ = defect β Λ F _ * _ * _
  ring

/-- A bounded energy changes the resampling identity by a small amount. -/
theorem abs_integral_defect_le (hp : Set.InjOn p (↑(neighborhood Λ ∪ S) : Set Site))
    (F : C(Pattern N S, ℝ)) (H : C(PeriodicConfig N T, ℝ)) {O : PeriodicConfig N T → ℝ}
    (hO : Continuous O) (ho : DependsOn O (p '' (Λ : Set Site))ᶜ) {δ : ℝ}
    (hδ : ∀ η, |H η - O η| ≤ δ) :
    |∫ η, defect β Λ F (extendPeriod p η) ∂(loadLaw β p H).toMeasure| ≤
      2 * ‖observe F‖ * (Real.exp δ - 1) := by
  let g (η : PeriodicConfig N T) := defect β Λ F (extendPeriod p η)
  have hg : Continuous g := (defect β Λ F).continuous.comp (continuous_extendPeriod N p)
  have hz := load_pos (N := N) β p H
  have h0 : (∫ η, g η * Real.exp (H η) ∂(torusLaw N β p).toMeasure) =
      ∫ η, g η * (Real.exp (H η) - Real.exp (O η)) ∂(torusLaw N β p).toMeasure := by
    simp only [mul_sub]
    have hs := integral_sub (μ := (torusLaw N β p).toMeasure)
      (f := fun η => g η * Real.exp (H η)) (g := fun η => g η * Real.exp (O η))
      (integrable_torus _ (hg.mul H.continuous.rexp)) (integrable_torus _ (hg.mul hO.rexp))
    rw [hs, integral_defect_exterior hp F hO ho, sub_zero]
  have hpt (η : PeriodicConfig N T) : ‖g η * (Real.exp (H η) - Real.exp (O η))‖ ≤
      2 * ‖observe F‖ * (Real.exp δ - 1) * Real.exp (H η) := by
    have h1 := abs_le.mp (hδ η)
    have h2 : |Real.exp (H η) - Real.exp (O η)| ≤ (Real.exp δ - 1) * Real.exp (H η) := by
      have e1 : Real.exp (O η) ≤ Real.exp δ * Real.exp (H η) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
      have e2 : Real.exp (H η) ≤ Real.exp δ * Real.exp (O η) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
      have e3 : 1 ≤ Real.exp δ := Real.one_le_exp ((abs_nonneg _).trans (hδ η))
      have e4 : Real.exp (H η) * Real.exp (-δ) ≤ Real.exp (O η) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
      have e5 : 2 ≤ Real.exp δ + Real.exp (-δ) := by
        have := Real.add_one_le_exp δ
        have := Real.add_one_le_exp (-δ)
        linarith
      have e6 := mul_le_mul_of_nonneg_right e5 (Real.exp_pos (H η)).le
      rw [abs_le]
      constructor <;> linarith
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (abs_defect_le β Λ F _) h2 (abs_nonneg _) (by positivity)
  rw [integral_loadLaw, abs_div, abs_of_pos hz, div_le_iff₀ hz, ← integral_const_mul]
  change |∫ η, g η * Real.exp (H η) ∂(torusLaw N β p).toMeasure| ≤ _
  rw [h0, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (integrable_torus _ (H.continuous.rexp.const_mul _))
    (ae_of_all _ hpt)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window
end

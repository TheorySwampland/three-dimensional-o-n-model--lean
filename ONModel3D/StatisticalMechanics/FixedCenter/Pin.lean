module

public import ONModel3D.StatisticalMechanics.FixedCenter.AxisBoundary
public import ONModel3D.StatisticalMechanics.FixedCenter.Concentration
import ONModel3D.StatisticalMechanics.FiniteDLR
import ONModel3D.StatisticalMechanics.BondTransform

/-! Exterior field limit from center-plane/twoblock.md, lines 28–36.
The field fixes only the spins outside the inner volume. The expectation
after interior resampling is constant on this full set of maximizers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open Filter MeasureTheory PhaseDiagram
open scoped Topology InnerProductSpace

variable {N : ℕ+} {Λ Ω : Finset Site}

def outside (Λ Ω : Finset Site) : Finset ↥Ω :=
  Finset.univ.filter (fun y => y.val ∉ Λ)

def poleSpin (i : Fin N) : Spin N :=
  ⟨Length.pole i, mem_sphere_zero_iff_norm.mpr (Length.norm_pole i)⟩

def exterior (Λ Ω : Finset Site) (i : Fin N) (η : Pattern N Ω) : ℝ :=
  ∑ y ∈ outside Λ Ω, (η y).val i

theorem continuous_exterior (Λ Ω : Finset Site) (i : Fin N) :
    Continuous (exterior Λ Ω i) :=
  continuous_finsetSum _ fun y _ =>
    (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply y))

theorem poleSpin_apply (i : Fin N) : (poleSpin i).val i = 1 := by
  simp [poleSpin, Length.pole_apply]

private theorem height_le (i : Fin N) (s : Spin N) : s.val i ≤ (poleSpin i).val i := by
  rw [poleSpin_apply]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le s.val i).trans_eq (norm_eq_of_mem_sphere s)

theorem exterior_le (Λ Ω : Finset Site) (i : Fin N) (η : Pattern N Ω) :
    exterior Λ Ω i η ≤ exterior Λ Ω i (fun _ => poleSpin i) :=
  Finset.sum_le_sum fun y _ => height_le i (η y)

private theorem pole_of_max (i : Fin N) (s : Spin N) (hs : s.val i = (poleSpin i).val i) :
    s = poleSpin i := by
  apply Subtype.ext
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
    show ⟪(poleSpin i).val, s.val⟫_ℝ = s.val i from Length.inner_pole i _, hs, poleSpin_apply]
  norm_num

theorem fill_exterior_max (i : Fin N) (η : Pattern N Ω)
    (he : exterior Λ Ω i η = exterior Λ Ω i (fun _ => poleSpin i))
    (x : Site) (hx : x ∉ Λ) :
    fillRegion Ω (fun _ => poleSpin i) η x = poleSpin i := by
  by_cases h : x ∈ Ω
  · rw [fillRegion, dite_eq_left h]
    apply pole_of_max
    have hh (y : ↥Ω) (_ : y ∈ outside Λ Ω) : (η y).val i ≤ (poleSpin i).val i :=
      height_le i (η y)
    exact (Finset.sum_eq_sum_iff_of_le hh).mp he ⟨x, h⟩ (by simp [outside, hx])
  · rw [fillRegion, dite_eq_right h]

theorem patternLaw_openPos (β : ℝ) (Ω : Finset Site) (b : Site → SpinSpace N) :
    (patternLaw β Ω b).toMeasure.IsOpenPosMeasure := by
  have : (reference N Ω).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (fun _ : ↥Ω => sphereLaw N)
  let Z := ∫ η, weight β Ω b η ∂reference N Ω
  have hZ : 0 < Z := partition_pos _ _ _
  have hac : reference N Ω ≪ (patternLaw β Ω b).toMeasure := by
    change reference N Ω ≪ (reference N Ω).withDensity
      (fun η => ENNReal.ofReal (weight β Ω b η / Z))
    refine withDensity_absolutelyContinuous'
      ((continuous_weight β Ω b).div_const Z).measurable.ennreal_ofReal.aemeasurable ?_
    exact ae_of_all _ fun η =>
      (ENNReal.ofReal_pos.mpr (div_pos (show 0 < weight β Ω b η from Real.exp_pos _) hZ)).ne'
  exact hac.isOpenPosMeasure

/-- The normalized exterior density passes through interior resampling. -/
theorem integral_tilted_resample (β : ℝ) (i : Fin N) (h : neighborhood Λ ⊆ Ω)
    (b : Site → SpinSpace N) (F : C(SpinConfiguration N, ℝ)) (t : ℝ) :
    (∫ η, F (fillRegion Ω (fun _ => poleSpin i) η)
      ∂(patternLaw β Ω b).toMeasure.tilted (fun η => t * exterior Λ Ω i η)) =
    ∫ η, resample β Λ F (fillRegion Ω (fun _ => poleSpin i) η)
      ∂(patternLaw β Ω b).toMeasure.tilted (fun η => t * exterior Λ Ω i η) := by
  let σ : SpinConfiguration N := fun _ => poleSpin i
  let Z := ∫ η, Real.exp (t * exterior Λ Ω i η) ∂(patternLaw β Ω b).toMeasure
  let W : C(SpinConfiguration N, ℝ) :=
    ⟨fun τ => Real.exp (t * exterior Λ Ω i (fun y => τ y.val)) / Z,
      (((continuous_exterior Λ Ω i).comp
        (continuous_pi fun y => continuous_apply y.val)).const_mul t).rexp.div_const Z⟩
  have wo (τ : SpinConfiguration N) (ξ : Pattern N Λ) : W (fillRegion Λ τ ξ) = W τ := by
    have he : exterior Λ Ω i (fun y => fillRegion Λ τ ξ y.val) =
        exterior Λ Ω i (fun y => τ y.val) := by
      apply Finset.sum_congr rfl
      intro y hy
      dsimp only
      rw [fillRegion, dite_eq_right (Finset.mem_filter.mp hy).2]
    exact congrArg (fun a => Real.exp (t * a) / Z) he
  have wi (η : Pattern N Ω) : W (fillRegion Ω σ η) = Real.exp (t * exterior Λ Ω i η) / Z := by
    have he : (fun y : ↥Ω => fillRegion Ω σ η y.val) = η := by
      funext y
      rw [fillRegion, dite_eq_left y.property]
    exact congrArg (fun ζ => Real.exp (t * exterior Λ Ω i ζ) / Z) he
  have hw (τ : SpinConfiguration N) : resample β Λ (W * F) τ = W τ * resample β Λ F τ := by
    simp only [resample, finiteExpectation, ContinuousMap.mul_apply, wo, mul_assoc,
      integral_const_mul, mul_div_assoc]
  have hres := integral_resample_of_interior β h b σ (W * F)
  rw [volumeLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill Ω σ).aemeasurable (W * F).continuous.aestronglyMeasurable,
    integral_map (continuous_fill Ω σ).aemeasurable
      (continuous_resample β Λ (W * F)).aestronglyMeasurable] at hres
  simp only [hw, ContinuousMap.mul_apply, wi] at hres
  rw [integral_tilted, integral_tilted]
  exact hres

theorem tendsto_pin (β : ℝ) (i : Fin N) (h : neighborhood Λ ⊆ Ω)
    (b : Site → SpinSpace N) (F : C(SpinConfiguration N, ℝ)) :
    Tendsto (fun t : ℝ => ∫ η, F (fillRegion Ω (fun _ => poleSpin i) η)
      ∂(patternLaw β Ω b).toMeasure.tilted (fun η => t * exterior Λ Ω i η))
      atTop (𝓝 (∫ σ, F σ ∂(aligned β i Λ).toMeasure)) := by
  have := patternLaw_openPos β Ω b
  simp_rw [integral_tilted_resample β i h b F]
  refine tendsto_tilted_of_max _ (x := fun _ => poleSpin i) (continuous_exterior Λ Ω i)
    ((continuous_resample β Λ F).comp (continuous_fill Ω (fun _ => poleSpin i)))
    (exterior_le Λ Ω i) ?_
  intro η he
  let σ := fillRegion Ω (fun _ => poleSpin i) η
  let ξ : Pattern N Λ := fun y => σ y.val
  have heq : fillRegion Λ (fun _ => poleSpin i) ξ = σ := by
    funext x
    by_cases hx : x ∈ Λ
    · rw [fillRegion, dite_eq_left hx]
    · rw [fillRegion, dite_eq_right hx]
      exact (fill_exterior_max i η he x hx).symm
  change resample β Λ F σ = ∫ τ, F τ ∂(updateLaw β Λ (fun _ => poleSpin i)).toMeasure
  rw [← heq, resample_fill, integral_updateLaw]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
end

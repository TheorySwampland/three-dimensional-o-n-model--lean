module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Replica

/-! An insertion supported in the interior of a finite cube leaves
the exterior sampling kernel unchanged. The same is true for the
unweighted redraw of a hole inside that cube. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

variable {A : Finset Site} {E G J : Set Site} {p : Pair}

def ExteriorLaw (A : Finset Site) (E : Set Site) (μ : Measure Spin) : Prop :=
  ∀ X : Reading, Valid X → DependsOn X E →
    (∫ σ, X σ ∂μ) = ∫ σ, average A (rim A) X σ ∂μ

theorem ExteriorLaw.vacuum (A : Finset Site) (E : Set Site) :
    ExteriorLaw A E Wall.vacuum := fun _ hx _ => (vacuum_exterior A hx).symm

theorem ExteriorLaw.redraw (he : E ⊆ A ∪ G) (hr : (rim A : Set Site) ⊆ G)
    (hj : J ⊆ A) : ExteriorLaw A E (replaced G J) := by
  intro X hx hd
  rw [show replaced G J = resample Wall.vacuum G J from rfl,
    integral_resample _ _ _ hx,integral_resample _ _ _ (average_valid _ _ hx)]
  simp_rw [average_commute hx hd he hr hj]
  exact (vacuum_exterior A (average_valid G J hx)).symm

theorem ExteriorLaw.mix {Γ : Type*} [Countable Γ] [MeasurableSpace Γ]
    [MeasurableSingletonClass Γ] {V : Γ → ProbabilityMeasure Spin}
    (w : ProbabilityMeasure Γ) (hv : ∀ k, ExteriorLaw A E (V k).toMeasure) :
    ExteriorLaw A E (Patch.mix w V) := by
  intro X hx hd
  rw [mix_integral w _ hx,mix_integral w _ (average_valid _ _ hx)]
  exact tsum_congr fun k => congrArg (_ * ·) (hv k X hx hd)

theorem source_factor (p : Pair) :
    ∃ (Y : Reading) (C : ℝ), Valid Y ∧ (∀ A : Set Site, DependsOn p.source A → DependsOn Y A) ∧
      ∀ X : Reading, (∫ σ, X σ ∂(fieldMeasure p).toMeasure) =
        C * (∫ σ, Y σ * X σ ∂vacuum) := by
  let C := ‖p.X * p.Y‖ + 1
  have hc : 0 < C := by unfold C; positivity
  let Y := fun σ => p.source σ / C
  have hy : Valid Y := by
    refine ⟨p.source_measurable.div_const C,fun σ => ⟨div_nonneg (p.source_nonneg σ) hc.le,?_⟩⟩
    refine (div_le_one hc).mpr ((le_abs_self _).trans ?_)
    exact (show |p.source σ| ≤ ‖p.X * p.Y‖ from (p.X * p.Y).norm_coe_le_norm σ).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨Y,C,hy,fun _ hd _ _ he => congrArg (· / C) (hd he),fun X => ?_⟩
  change (∫ σ, X σ ∂vacuum.withDensity (fun σ => ENNReal.ofReal (p.source σ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul p.source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (p.source_nonneg _),smul_eq_mul,← mul_assoc]
  exact congrArg (· * X σ) (mul_div_cancel₀ (p.source σ) hc.ne').symm

theorem ExteriorLaw.insert (hp : DependsOn p.source (A : Set Site)) :
    ExteriorLaw A E (fieldMeasure p).toMeasure := by
  obtain ⟨Y,C,hy,hd,he⟩ := source_factor p
  intro X hx _
  rw [he,he,← vacuum_exterior A (hy.mul hx)]
  refine congrArg (C * ·) (integral_congr_ae (.of_forall fun σ => ?_))
  unfold average
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun τ => congrArg (· * X (paste A (σ,τ)))
    (paste_left A (hd _ hp) _))

noncomputable def normalizedLaw (μ : FiniteMeasure Spin) : ProbabilityMeasure Spin :=
  let : Nonempty Spin := nonempty_of_isProbabilityMeasure vacuum
  μ.normalize

theorem ExteriorLaw.normalized {μ : FiniteMeasure Spin} (hv : ExteriorLaw A E μ.toMeasure)
    (hn : μ ≠ 0) : ExteriorLaw A E (normalizedLaw μ).toMeasure := by
  let : Nonempty Spin := nonempty_of_isProbabilityMeasure Wall.vacuum
  intro X hx hd
  unfold normalizedLaw
  rw [μ.toMeasure_normalize_eq_of_ne_zero hn,integral_smul_nnreal_measure,
    integral_smul_nnreal_measure,hv X hx hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

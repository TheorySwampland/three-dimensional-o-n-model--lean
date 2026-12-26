module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Square

/-! Local square integrability of the orthogonal functions is enough
for regularization on every fixed compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory

variable {ι : Type} [Fintype ι] {μ : Measure (ι → ℝ)} {ρ f : (ι → ℝ) → ℝ}

structure Density (μ : Measure (ι → ℝ)) (ρ : (ι → ℝ) → ℝ) : Prop where
  measure : μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x))
  continuous : Continuous ρ
  pos : ∀ x, 0 < ρ x

structure LocalSq (f : (ι → ℝ) → ℝ) : Prop where
  measurable : Measurable f
  sq : LocallyIntegrable (fun x => f x ^ 2) volume

theorem Density.integral (h : Density μ ρ) (F : (ι → ℝ) → ℝ) :
    ∫ x, F x ∂μ = ∫ x, ρ x * F x := by
  rw [h.measure, integral_withDensity_eq_integral_toReal_smul
    h.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.pos _).le, smul_eq_mul]

theorem Density.integrable (h : Density μ ρ) (hf : Integrable f μ) :
    Integrable (fun x => ρ x * f x) := by
  rw [h.measure, integrable_withDensity_iff_integrable_smul'
    h.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hf
  simpa only [ENNReal.toReal_ofReal (h.pos _).le, smul_eq_mul] using hf

theorem Density.localSq (h : Density μ ρ) (hf : MemLp f 2 μ) (hm : Measurable f) :
    LocalSq f := by
  refine ⟨hm,?_⟩
  have hi := (h.integrable hf.integrable_sq).locallyIntegrable.mul_continuous
    (h.continuous.inv₀ fun x => (h.pos x).ne')
  simpa only [Pi.inv_apply, mul_right_comm (ρ _) (_ ^ 2), mul_inv_cancel₀ (h.pos _).ne',
    one_mul] using hi

theorem LocalSq.memLp (h : LocalSq f) {K : Set (ι → ℝ)} (hk : IsCompact K) :
    MemLp f 2 (volume.restrict K) :=
  (memLp_two_iff_integrable_sq h.measurable.aestronglyMeasurable).mpr
    (h.sq.integrableOn_isCompact hk)

theorem LocalSq.locallyIntegrable (h : LocalSq f) : LocallyIntegrable f volume := by
  refine locallyIntegrable_iff.mpr fun K hk => ?_
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  exact (h.memLp hk).integrable (by norm_num)

theorem LocalSq.truncate (h : LocalSq f) {K : Set (ι → ℝ)} (hk : IsCompact K) :
    MemLp (K.indicator f) 2 :=
  (memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet).mpr (h.memLp hk)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end

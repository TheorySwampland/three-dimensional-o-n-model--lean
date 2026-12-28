module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Test

/-! A version of magnetic separation requiring only joint characteristic
tests of the two unnormalized laws. The auxiliary filter can include
arbitrary nested choices of scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology ENNReal

variable {Ω ι I : Type*} [MeasurableSpace Ω] {l : Filter ι} {B K k : ℕ}
  {v : Belt Ω B K} {n : ι → ℕ} {t ε : ℝ} {f : ι → Frame Ω} {p : ι → Pair}

/-- The joint characteristic function is evaluated on the original
linear readings, under the vacuum and with the physical source weight.
No convergence of moments or of real-valued laws is imposed. -/
structure Phase (l : Filter ι) (t : ℝ) (n : ι → ℕ) (p : ι → Pair) (I : Type*) where
  table : Table ι I
  plain : ProbabilityMeasure (I → ℝ)
  charged : ProbabilityMeasure (I → ℝ)
  singular : plain.toMeasure.MutuallySingular charged.toMeasure
  first : ∀ {k : ℕ} (a : Fin k → I) (u : Fin k → ℝ), Tendsto
    (fun i => ∫ σ, character u (select a (table.read t (n i) i σ)) ∂vacuum)
    l (𝓝 (∫ x, character u (select a x) ∂plain.toMeasure))
  second : ∀ {k : ℕ} (a : Fin k → I) (u : Fin k → ℝ), Tendsto
    (fun i => ∫ σ, (p i).source σ • character u (select a (table.read t (n i) i σ)) ∂vacuum)
    l (𝓝 (∫ x, character u (select a x) ∂charged.toMeasure))

theorem continuous_character (u : Fin k → ℝ) : Continuous (character u) := by
  unfold character
  fun_prop

private theorem marginal_phase (a : Fin k → I) (μ : ProbabilityMeasure (I → ℝ))
    (u : Fin k → ℝ) :
    (∫ x, character u x ∂(marginal a μ).toMeasure) =
      ∫ x, character u (select a x) ∂μ.toMeasure :=
  integral_map (measurable_select a).aemeasurable (continuous_character u).aestronglyMeasurable

private theorem plain_phase (F : Table ι I) (a : Fin k → I) (u : Fin k → ℝ) (i : ι)
    (t : ℝ) (N : ℕ) :
    (∫ x, character u x ∂(F.sample a t N i ⟨vacuum,inferInstance⟩).toMeasure) =
      ∫ σ, character u (select a (F.read t N i σ)) ∂vacuum :=
  integral_map ((measurable_select a).comp (F.measurable ..)).aemeasurable
    (continuous_character u).aestronglyMeasurable

private theorem source_phase (F : Table ι I) (a : Fin k → I) (u : Fin k → ℝ) (i : ι)
    (t : ℝ) (N : ℕ) (p : Pair) :
    (∫ x, character u x ∂(F.sample a t N i (fieldMeasure p)).toMeasure) =
      ∫ σ, p.source σ • character u (select a (F.read t N i σ)) ∂vacuum := by
  change (∫ x, character u x ∂(vacuum.withDensity (ENNReal.ofReal ∘ p.source)).map
    (select a ∘ F.read t N i)) = _
  rw [integral_map ((measurable_select a).comp (F.measurable ..)).aemeasurable
    (continuous_character u).aestronglyMeasurable]
  simp only [Function.comp_def]
  rw [integral_withDensity_eq_integral_toReal_smul p.source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (p.source_nonneg _)]

private theorem weak {P : ι → FiniteMeasure (Fin k → ℝ)} {μ : FiniteMeasure (Fin k → ℝ)}
    (h : Tendsto P l (𝓝 μ)) : WeakPhase l P μ := by
  intro u
  let g := BoundedContinuousFunction.ofNormedAddCommGroup (character u) (continuous_character u)
    1 fun x => by unfold character; rw [Complex.norm_exp_ofReal_mul_I]
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h g

def Limit.phase (h : Limit l t n p I) : Phase l t n p I where
  table := h.table
  plain := h.plain
  charged := h.charged
  singular := h.singular
  first a u := by
    have ht := weak (h.first a) u
    simp_rw [marginal_phase,plain_phase] at ht
    exact ht
  second a u := by
    have ht := weak (h.second a) u
    simp_rw [marginal_phase,source_phase] at ht
    exact ht

theorem Phase.normalize (h : Phase l t n p I) :
    Tendsto (fun i => ∫ σ, (p i).source σ ∂vacuum) l (𝓝 1) := by
  have ht := h.second (Fin.elim0 : Fin 0 → I) 0
  simp [character,Complex.real_smul,integral_complex_ofReal] at ht
  simpa only [Function.comp_def,Complex.ofReal_re,Complex.one_re] using
    (Complex.continuous_re.tendsto _).comp ht

theorem Phase.first_phase (h : Phase l t n p I) (a : Fin k → I) :
    WeakPhase l (fun i => h.table.sample a t (n i) i ⟨vacuum,inferInstance⟩)
      (marginal a h.plain) := by
  intro u
  simp_rw [marginal_phase,plain_phase]
  exact h.first a u

theorem Phase.second_phase (h : Phase l t n p I) (a : Fin k → I) :
    WeakPhase l (fun i => h.table.sample a t (n i) i (fieldMeasure (p i)))
      (marginal a h.charged) := by
  intro u
  simp_rw [marginal_phase,source_phase]
  exact h.second a u

/-- A periodic detector is sufficient. Its period is chosen using the two
limiting probability laws, independently of the lattice tail behavior. -/
theorem Phase.detector (h : Phase l t n (fun i => (f i).pair) I)
    (hv : ∀ᶠ i in l, (v.law (n i) betaChi).toMeasure.map v.spin = vacuum)
    (hε : 0 < ε) (he : ε < 1) :
    ∃ b > (0 : ℝ), ∃ D : ι → Detector,
      (∀ i, 6 * (D i).L * (D i).C * b ≤ 1) ∧
      (∀ᶠ i in l, ((f i).original v (n i)).real ((D i).low v.spin t (n i)) < ε) ∧
      ∀ᶠ i in l, vacuum.real ((D i).high t (n i)) < ε := by
  obtain ⟨k,a,R,hh,hl⟩ := cylinder_rule h.singular hε he
  have hi (μ : ProbabilityMeasure (I → ℝ)) : IsProbabilityMeasure (marginal a μ).toMeasure :=
    inferInstanceAs (IsProbabilityMeasure (μ.toMeasure.map (select a)))
  obtain ⟨G,hh',hl'⟩ := (h.first_phase a).rule (h.second_phase a) he (G := R) hh hl
  obtain ⟨C,hC,hb⟩ := h.table.uniform a
  let D := h.table.detector a G hC hb
  have hL := G.pos
  have hpos : 0 < 6 * G.L * C := by positivity
  refine ⟨_,inv_pos.mpr hpos,D,fun _ => (mul_inv_cancel₀ hpos.ne').le,?_,?_⟩
  · filter_upwards [hl',hv] with i hi hm
    let S := (select a ∘ h.table.read t (n i) i) ⁻¹' G.low
    have hs : MeasurableSet S := G.closed_low.measurableSet.preimage
      ((measurable_select a).comp (h.table.measurable ..))
    have hs' : ((f i).original v (n i)).real (v.spin ⁻¹' S) < ε := by
      rw [← map_measureReal_apply v.measurable hs, map_original (f i) _ hm]
      unfold S
      rw [← map_measureReal_apply ((measurable_select a).comp (h.table.measurable ..))
        G.closed_low.measurableSet]
      exact hi
    have : IsFiniteMeasure ((f i).original v (n i)) := (f i).pair.original_finite v.measurable _
    refine (measureReal_mono ?_).trans_lt hs'
    exact fun ω hx => (show (D i).read t (n i) (v.spin ω) < 2 / 3 from hx).le
  · filter_upwards [hh'] with i hi
    have hs : vacuum.real ((select a ∘ h.table.read t (n i) i) ⁻¹' G.high) < ε := by
      rw [← map_measureReal_apply ((measurable_select a).comp (h.table.measurable ..))
        G.closed_high.measurableSet]
      exact hi
    refine (measureReal_mono ?_).trans_lt hs
    exact fun σ hx => (show 1 / 3 < (D i).read t (n i) σ from hx).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

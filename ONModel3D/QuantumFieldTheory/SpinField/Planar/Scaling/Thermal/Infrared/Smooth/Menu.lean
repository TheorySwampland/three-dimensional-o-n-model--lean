module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth.Reader
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! A continuous cutoff transfers a tail bound to all sufficiently late laws. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom Stress.Fixed.Gap.Report
open scoped Topology BoundedContinuousFunction

theorem cutoff {μ : FieldLaw 2} {ρ : ℕ → FieldLaw 2}
    (h : Tendsto ρ atTop (𝓝 μ)) {f : Field 2 → ℝ} (hf : Continuous f)
    {d : ℝ} (hd : 0 < d) :
    ∃ (R : ℝ) (U : Field 2 →ᵇ ℝ),
      (∀ ω, 0 ≤ U ω) ∧ (∀ ω, R < f ω → U ω = 2) ∧
        ∀ᶠ i in atTop, (∫ ω, U ω ∂(ρ i).toMeasure) ≤ d := by
  let G (n : ℕ) (ω : Field 2) := min 2 (max 0 (f ω - n))
  have hc (n) : Continuous (G n) := continuous_const.min
    (continuous_const.max (hf.sub continuous_const))
  have hp (n ω) : 0 ≤ G n ω := le_min zero_le_two (le_max_left ..)
  have hb (n ω) : ‖G n ω‖ ≤ 2 :=
    (Real.norm_of_nonneg (hp n ω)).trans_le (min_le_left ..)
  let U (n) := BoundedContinuousFunction.ofNormedAddCommGroup (G n) (hc n) _ (hb n)
  have ht : Tendsto (fun n => ∫ ω, G n ω ∂μ.toMeasure) atTop (𝓝 0) := by
    have h₀ (ω) : Tendsto (fun n => G n ω) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f ω))] with n hn
      simp [G,max_eq_left (sub_nonpos.mpr hn)]
    have hi := tendsto_integral_of_dominated_convergence (F := G) (f := fun _ => 0)
      (fun _ => 2) (fun n => (hc n).aestronglyMeasurable)
      (integrable_const (μ := μ.toMeasure) 2) (fun n => ae_of_all _ (hb n)) (ae_of_all _ h₀)
    rwa [integral_zero] at hi
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hd).exists
  refine ⟨(n:ℝ)+2,U n,hp n,fun ω hω => ?_,?_⟩
  · exact min_eq_left ((le_sub_iff_add_le'.mpr hω.le).trans (le_max_right ..))
  exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h (U n)).eventually_lt_const
    hn).mono fun _ hi => hi.le

theorem menu {μ : FieldLaw 2} {ρ : ℕ → FieldLaw 2}
    (h : Tendsto ρ atTop (𝓝 μ)) {τ : Type} [Fintype τ]
    {F : Field 2 → τ → ℝ} (hF : Continuous F)
    {noise : ProbabilityMeasure ℝ} (hn : noise.toMeasure ≪ volume)
    (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → C((Fin m → ℝ),ℝ)),
      (∀ j x, |g j x| ≤ 1) ∧ ∀ᶠ i in atTop, ∀ (w : Fin m → τ) (q : (Fin m → ℝ) → ℝ),
        Test q 1 → ∃ j, (∫ ω, |smooth noise q (fun k => F ω (w k)) -
          g j (fun k => F ω (w k))| ∂(ρ i).toMeasure) ≤ d + d := by
  obtain ⟨R,U,h₀,hout,ht⟩ := cutoff h hF.norm hd
  obtain ⟨ι,hι,g,hg,hcover⟩ := readers hn
    (isCompact_closedBall (0 : Fin m → ℝ) R) hd
  refine ⟨ι,hι,g,hg,?_⟩
  filter_upwards [ht] with i hi w q hq
  obtain ⟨j,hj⟩ := hcover q hq
  let X (ω : Field 2) := fun k => F ω (w k)
  have hX : Continuous X := continuous_pi fun k => (continuous_apply (w k)).comp hF
  have hx := (smooth_test noise hq).comp hX.measurable
  have hy : Test (fun ω => g j (X ω)) 1 := ⟨((g j).continuous.comp hX).measurable,fun _ => hg _ _⟩
  let M := (ρ i).toMeasure
  refine ⟨j,(integral_mono ((hx.integrable M).sub (hy.integrable M)).abs
    ((integrable_const d).fun_add (U.integrable M)) ?_).trans ?_⟩
  · intro ω
    by_cases hb : ‖F ω‖ ≤ R
    · have hR := (norm_nonneg _).trans hb
      have hm : X ω ∈ Metric.closedBall 0 R := by
        rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR]
        exact fun k => (norm_le_pi_norm (F ω) (w k)).trans hb
      exact (hj _ hm).trans (le_add_of_nonneg_right (h₀ ω))
    change |smooth noise q (X ω) - g j (X ω)| ≤ d + U ω
    rw [hout ω (lt_of_not_ge hb)]
    exact (abs_sub ..).trans (((add_le_add (hx.2 ω) (hy.2 ω)).trans_eq one_add_one_eq_two).trans
      (le_add_of_nonneg_left hd.le))
  rw [integral_add (integrable_const _) (U.integrable M),integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth
end

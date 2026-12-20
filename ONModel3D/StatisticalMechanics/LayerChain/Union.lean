module

public import ONModel3D.StatisticalMechanics.Region
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Extending product tests to the union of two regions in center-plane/short.md,
lines 26–30 and 46–54. As in Region and CenterPlane.Projection, pair the
retained configurations and compare two finite positive densities. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open MeasureTheory Filter

variable {N : ℕ+} {μ ν : Measure (SpinConfiguration N)} {U V : Set Site}

theorem agreesOn_union_of_products [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ F : C(SpinConfiguration N, ℝ), DependsOn F U →
      ∀ G : C(SpinConfiguration N, ℝ), DependsOn G V →
        (∫ σ, F σ * G σ ∂μ) = ∫ σ, F σ * G σ ∂ν) :
    AgreesOn μ ν (U ∪ V) := by
  classical
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let τ : SpinConfiguration N := fun _ => s
  let p (σ : SpinConfiguration N) := (keep U τ σ, keep V τ σ)
  have hp : Continuous p := (keep U τ).continuous.prodMk (keep V τ).continuous
  have he : μ.map p = ν.map p := by
    apply Measure.ext_of_integral_mul_boundedContinuousFunction
    intro F G
    have hc : Continuous fun z : SpinConfiguration N × SpinConfiguration N => F z.1 * G z.2 :=
      (F.continuous.comp continuous_fst).mul (G.continuous.comp continuous_snd)
    rw [integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable,
      integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable]
    exact h (F.toContinuousMap.comp (keep U τ))
      (fun _ _ hU => congrArg F (dependsOn_keep U τ hU))
      (G.toContinuousMap.comp (keep V τ))
      (fun _ _ hV => congrArg G (dependsOn_keep V τ hV))
  intro T hT
  let join (z : SpinConfiguration N × SpinConfiguration N) : SpinConfiguration N :=
    fun x => if x ∈ U then z.1 x else z.2 x
  have hj : Continuous join := by
    refine continuous_pi fun x => ?_
    by_cases hx : x ∈ U
    · simp only [join, ite_eq_left hx]
      exact (continuous_apply x).comp continuous_fst
    · simp only [join, ite_eq_right hx]
      exact (continuous_apply x).comp continuous_snd
  have ht (σ : SpinConfiguration N) : T (join (p σ)) = T σ := by
    apply hT
    intro x hx
    unfold join p
    by_cases hu : x ∈ U
    · exact (ite_eq_left hu).trans (keep_mem τ σ hu)
    · exact (ite_eq_right hu).trans (keep_mem τ σ (hx.resolve_left hu))
  have hmap := congrArg (fun ρ => ∫ z, T (join z) ∂ρ) he
  have hc : Continuous (fun z => T (join z)) := T.continuous.comp hj
  rw [integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable,
    integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable] at hmap
  simpa only [ht] using hmap

theorem integral_union_zero {Z : SpinConfiguration N → ℝ} (hi : Integrable Z μ)
    (h : ∀ F : C(SpinConfiguration N, ℝ), DependsOn F U →
      ∀ G : C(SpinConfiguration N, ℝ), DependsOn G V →
        (∫ σ, F σ * G σ * Z σ ∂μ) = 0)
    (T : C(SpinConfiguration N, ℝ)) (hT : DependsOn T (U ∪ V)) :
    (∫ σ, T σ * Z σ ∂μ) = 0 := by
  let w (σ : SpinConfiguration N) := |Z σ| + Z σ
  have hw : Integrable w μ := hi.abs.add hi
  have hn (σ : SpinConfiguration N) : 0 ≤ w σ :=
    neg_le_iff_add_nonneg.mp (neg_le_abs (Z σ))
  let ρ := μ.withDensity fun σ => ENNReal.ofReal (w σ)
  let κ := μ.withDensity fun σ => ENNReal.ofReal |Z σ|
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hw.hasFiniteIntegral
  have : IsFiniteMeasure κ := isFiniteMeasure_withDensity_ofReal hi.abs.hasFiniteIntegral
  have he (F : C(SpinConfiguration N, ℝ)) :
      (∫ σ, F σ ∂ρ) = (∫ σ, F σ ∂κ) ↔ (∫ σ, F σ * Z σ ∂μ) = 0 := by
    unfold ρ κ
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hi.abs.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _), ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
    unfold w
    simp only [add_mul, mul_comm (Z _) (F _)]
    rw [integral_add (hi.abs.mul_bdd F.continuous.aestronglyMeasurable
        (Eventually.of_forall F.norm_coe_le_norm))
      (hi.bdd_mul F.continuous.aestronglyMeasurable (Eventually.of_forall F.norm_coe_le_norm)),
      add_eq_left]
  apply (he T).mp
  refine agreesOn_union_of_products (U := U) (V := V) ?_ T hT
  exact fun F hF G hG => (he (F * G)).mpr (h F hF G hG)

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end

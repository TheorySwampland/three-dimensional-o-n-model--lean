module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Exterior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.FieldReflection

/-! The common positive-field limit on dyadic and skew tori is a mixing,
reflection-positive state. The extension from cylinders uses the same
mean-square approximation as in PhaseDiagram.StrongMixing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open Filter MeasureTheory ProbabilityTheory PhaseDiagram
open ExternalField (selectedState selectedState_spec)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState covariance_sq_le)
open QuantumFieldTheory.SpinField.Critical
  (axis_all_offsets diagonal_all_offsets cubic_of_tendsto skewProjection eventually_injOn_skew)
open scoped Topology

variable {N : ℕ+} {β h : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {X Y : SpinConfiguration N → ℝ}

private theorem approx (hX : MemLp X 2 ν.toMeasure) {ε : ℝ} (hε : 0 < ε)
    (K : ℝ) (hk : 0 ≤ K) :
    ∃ (S : Finset Site) (F : C(Pattern N S, ℝ)),
      variance (X - ⇑(observe F)) ν.toMeasure * K ≤ ε ^ 2 := by
  have hd : 0 < K + 1 := by positivity
  obtain ⟨S, F, hF⟩ := exists_cylinder_L2 hX (div_pos (pow_pos hε 2) hd)
  have hv := variance_le_expectation_sq
    (hX.aestronglyMeasurable.sub (observe F).continuous.aestronglyMeasurable)
  refine ⟨S, F, ?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (variance_nonneg _ _)).trans ((lt_div_iff₀ hd).mp (hv.trans_lt hF)).le

theorem covariance_limit {e : Spin N} (hs : ExternalField.IsSelected β e h ν)
    (hX : MemLp X 2 ν.toMeasure) (hY : MemLp Y 2 ν.toMeasure) :
    Tendsto (fun a : Site => covariance X (Y ∘ shift a) ν.toMeasure) cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε / 3 := by positivity
  obtain ⟨S, F, hf⟩ := approx hX hd _ (variance_nonneg Y ν.toMeasure)
  obtain ⟨T, G, hg⟩ := approx hY hd _ (variance_nonneg (observe F) ν.toMeasure)
  have hF : MemLp (observe F) 2 ν.toMeasure :=
    (observe F).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hG : MemLp (observe G) 2 ν.toMeasure :=
    (observe G).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_lag hs (observe F) G) _ hd] with a ha
  have ht : MeasurePreserving (shift a) ν.toMeasure ν.toMeasure := hs.stationary a
  have hy := hY.comp_measurePreserving ht
  have hG' := hG.comp_measurePreserving ht
  have ha₁ : |covariance X (Y ∘ shift a) ν.toMeasure -
      covariance (observe F) (Y ∘ shift a) ν.toMeasure| ≤ ε / 3 := by
    rw [← covariance_sub_left hX hF hy]
    apply le_of_sq_le_sq _ hd.le
    rw [sq_abs]
    refine (covariance_sq_le (hX.sub hF) hy).trans ?_
    rw [show variance (Y ∘ shift a) ν.toMeasure = variance Y ν.toMeasure from
      ht.variance_fun_comp hY.aemeasurable]
    exact hf
  have ha₂ : |covariance (observe F) (Y ∘ shift a) ν.toMeasure -
      covariance (observe F) (observe G ∘ shift a) ν.toMeasure| ≤ ε / 3 := by
    rw [← covariance_sub_right hF hy hG']
    apply le_of_sq_le_sq _ hd.le
    rw [sq_abs]
    refine (covariance_sq_le hF (hy.sub hG')).trans ?_
    rw [show variance (Y ∘ shift a - observe G ∘ shift a) ν.toMeasure =
      variance (Y - ⇑(observe G)) ν.toMeasure from
      ht.variance_fun_comp (f := Y - ⇑(observe G)) (hY.sub hG).aemeasurable, mul_comm]
    exact hg
  have ha₃ : |covariance (observe F) (observe G ∘ shift a) ν.toMeasure| < ε / 3 := by
    rw [covariance_eq_sub hF hG']
    rw [Real.dist_eq, sub_zero] at ha
    exact ha
  rw [Real.dist_eq, sub_zero, abs_lt]
  rw [abs_le] at ha₁ ha₂
  rw [abs_lt] at ha₃
  constructor <;> linarith only [ha₁.1, ha₁.2, ha₂.1, ha₂.2, ha₃.1, ha₃.2]

/-- Both axis planes and both diagonal orientations survive the same limit. -/
theorem reflected (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (e : Fin N) :
    IsReflectionPositiveState (selectedState N β (ExternalField.unit e) h).toMeasure := by
  have hs := selectedState_spec hN hβ (ExternalField.unit e) hh
  have hu := tendsto_state (i := e) hN hβ hh (p := dyadicProjection) eventually_injOn_dyadic
  have hc := cubic_of_tendsto hu (Eventually.of_forall fun k => Face.cubic_fieldState β k e h)
  refine ⟨hs.stationary, fun _ _ _ _ _ _ hF hG => covariance_limit hs hF.memLp hG.memLp,
    hc, fun i => ?_, fun i j hij ε hε => ?_⟩
  · exact axis_all_offsets hs.stationary hc i
      (Face.wholePlane_of_dyadic (h := fun _ => h) (φ := id) tendsto_id hu i)
      (Face.bondPlane_of_dyadic hβ.le e (h := fun _ => h) (φ := id) tendsto_id hu i)
  · have hd := tendsto_state (i := e) hN hβ hh (p := fun k => skewProjection k i j ε)
      (eventually_injOn_skew i j ε hij hε)
    exact diagonal_all_offsets hs.stationary hc i j hij ε hε
      (Face.diagonal_of_skew i j ε hij hε (h := fun _ => h) (φ := id) tendsto_id hd)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end

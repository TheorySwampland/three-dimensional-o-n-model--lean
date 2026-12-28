module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Moment

/-! # Continuity of arbitrary mixed moments of the limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

open OrderedPhase Laplace
open scoped BoundedContinuousFunction ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ}
    {μ : FieldLaw 1} {C : ℝ} {f : SpinTest 1}

private theorem product_push {n : ℕ} {g : ℕ → Fin n → SpinTest 1} {v : Fin n → SpinTest 1}
    (hg : Tendsto g atTop (𝓝 v)) (μ : FieldLaw 1) :
    Tendsto (fun j => μ.map (fun ω => ∏ i, ω (g j i))) atTop
      (𝓝 (μ.map (fun ω => ∏ i, ω (v i)))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have he (u : Fin n → SpinTest 1) :
      (∫ t, F t ∂(μ.map (fun ω => ∏ i, ω (u i))).toMeasure) =
      ∫ ω, F (∏ i, ω (u i)) ∂μ.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map
      (continuous_product u).measurable.aemeasurable F.continuous.aestronglyMeasurable]
  simp only [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    (fun j => (F.continuous.comp (continuous_product (g j))).aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall fun _ => F.norm_coe_le_norm _) ?_
  filter_upwards with ω
  exact (F.continuous.tendsto _).comp
    (tendsto_finsetProd _ fun i _ => (ω.continuous.tendsto _).comp (tendsto_pi_nhds.mp hg i))

private def budget {n : ℕ} (C : ℝ) (v : Fin n → SpinTest 1) :=
  (1 : ℝ) + ∑ i, 2 * bound C (2*n) * (sampleSeminorm 1 (v i))^(2*n)

private theorem continuous_budget (C : ℝ) (n : ℕ) :
    Continuous (budget (n := n) C) :=
  continuous_const.add (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (((continuous_sampleSeminorm 1).comp (continuous_apply i)).pow _))

private theorem subproduct_sq {n : ℕ} [Nonempty (Fin n)]
    (ω : SpinField.Field 1) (v : Fin n → SpinTest 1) :
    (∏ i, ω (v i))^2 ≤ ∑ i, (ω (v i))^(2*n) := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => (ω (v j))^2) Finset.univ_nonempty
  rw [← Finset.prod_pow]
  refine (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) hmax).trans ?_
  rw [Fin.prod_const, ← pow_mul]
  exact Finset.single_le_sum (f := fun i => (ω (v i))^(2*n))
    (fun j _ => (even_two_mul n).pow_nonneg _) hi

private theorem Row.product_sq (r : Row ν s q μ C) {n : ℕ} (v : Fin n → SpinTest 1) :
    Integrable (fun ω => (∏ i, ω (v i))^2) μ.toMeasure ∧
    (∫ ω, (∏ i, ω (v i))^2 ∂μ.toMeasure) ≤ budget C v := by
  by_cases hn : n = 0
  · subst n
    simp [budget]
  have hk : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0,hk⟩⟩
  have hi (i : Fin n) := (r.even (v i) hk).1
  have hsum := integrable_finsetSum Finset.univ fun i _ => hi i
  have hle := fun ω => subproduct_sq ω v
  have hprod := hsum.mono_nonneg ((continuous_product v).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hle)
  refine ⟨hprod, (integral_mono hprod hsum hle).trans ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact le_add_of_nonneg_of_le zero_le_one (Finset.sum_le_sum fun i _ => (r.even (v i) hk).2)

theorem Row.integrable (r : Row ν s q μ C) (n : ℕ) (v : Fin n → SpinTest 1) :
    Integrable (fun ω => ∏ i, ω (v i)) μ.toMeasure :=
  ((memLp_two_iff_integrable_sq (continuous_product v).aestronglyMeasurable).mpr
    (r.product_sq v).1).integrable (by norm_num)

private theorem Row.push_sq (r : Row ν s q μ C) {n : ℕ} (v : Fin n → SpinTest 1) :
    let P := μ.map (fun ω => ∏ i, ω (v i))
    Integrable (fun x => x^2) P.toMeasure ∧ (∫ x, x^2 ∂P.toMeasure) ≤ budget C v := by
  have h : Continuous (fun x : ℝ => x^2) := by fun_prop
  have hv := (continuous_product v).measurable.aemeasurable (μ := μ.toMeasure)
  dsimp only
  rw [ProbabilityMeasure.toMeasure_map, integral_map hv h.aestronglyMeasurable,
    integrable_map_measure h.aestronglyMeasurable hv]
  exact r.product_sq v

theorem Row.continuous (r : Row ν s q μ C) (n : ℕ) :
    Continuous (fun v : Fin n → SpinTest 1 => mixedMoment μ v) := by
  refine continuous_iff_seqContinuous.mpr ?_
  intro g v hg
  have h := (continuous_budget C n).continuousAt.tendsto.comp hg
  obtain ⟨A, hA⟩ := h.bddAbove_range
  let P (u : Fin n → SpinTest 1) := μ.map (fun ω => ∏ i, ω (u i))
  have he (u : Fin n → SpinTest 1) :
      (∫ x, x ∂(P u).toMeasure) = mixedMoment μ u := by
    unfold P
    rw [ProbabilityMeasure.toMeasure_map, integral_map
      (continuous_product u).measurable.aemeasurable (show Continuous (fun x : ℝ => x) from continuous_id).aestronglyMeasurable]
    rfl
  have ht := NonzeroQFT.tendsto_integral_of_sq_bounds
    (g := fun x => x) (C := A) (product_push hg μ) continuous_id
    ⟨(r.push_sq v).1, (r.push_sq v).2.trans
      (le_of_tendsto' h (fun j => hA (Set.mem_range_self j)))⟩
    (fun j => ⟨(r.push_sq (g j)).1, (r.push_sq (g j)).2.trans
      (hA (Set.mem_range_self j))⟩)
  simp only [Function.comp_def, ← he]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end

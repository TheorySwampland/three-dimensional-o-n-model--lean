module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianShift

/-! A sharp local magnetic moment estimate from the compact moment densities and
the field similarity law. The constant is independent of the center and the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

open Critical.Interaction OrderedPhase.Flat

variable {n : ℕ} {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

theorem SameLaw.mixedMoment_eq {f g : Fin n → SpinTest 2} (h : SameLaw μ f g) :
    mixedMoment μ f = mixedMoment μ g := by
  have hx (u : Fin n → SpinTest 2) : Measurable (fun (ω : Field 2) i => ω (u i)) :=
    Measurable.of_eval fun i => (continuous_eval_const (u i)).measurable
  have hp : Measurable (fun a : Fin n → ℝ => ∏ i, a i) :=
    (continuous_finsetProd _ fun i _ => continuous_apply i).measurable
  have h' := congrArg (fun ρ : Measure (Fin n → ℝ) => ∫ a, ∏ i, a i ∂ρ) h
  simpa only [mixedMoment, integral_map (hx f).aemeasurable hp.aestronglyMeasurable,
    integral_map (hx g).aemeasurable hp.aestronglyMeasurable] using! h'

private theorem project_on_ball {M : ℝ} (hM : 0 ≤ M) (f : SpinTest 2)
    (hf : ∀ y, ‖f y‖ ≤ M) (hs : tsupport ⇑f ⊆ Metric.closedBall 0 4)
    (χ : RealTest) (hχ : ∀ y, 0 ≤ χ y) (hχ' : ∀ y, ‖y‖ ≤ 4 → χ y = 1)
    (i : Fin 2) (y : Point 2) :
    |projectTest (N := 2) i f y| ≤ |χ y| * M := by
  change |f y i| ≤ _
  rw [abs_of_nonneg (hχ y)]
  by_cases hy : y ∈ tsupport ⇑f
  · have h := Metric.mem_closedBall.mp (hs hy)
    rw [dist_zero_right] at h
    rw [hχ' y h, one_mul]
    exact (PiLp.norm_apply_le (f y) i).trans (hf y)
  · rw [image_eq_zero_of_notMem_tsupport hy]
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    exact mul_nonneg (hχ _) hM

private theorem moment_bound_on_ball (hm : WardMoments μ)
    (hk : RepresentsCompactMoments μ K) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∀ f : SpinTest 2,
      (∀ y, ‖f y‖ ≤ M) → tsupport ⇑f ⊆ Metric.closedBall 0 4 →
      |∫ ω, (ω f)^n ∂μ.toMeasure| ≤ C * M^n := by
  obtain ⟨χ, hc, hχ, hχ'⟩ := exists_dominating_window 4
  let V (l : Fin n → Fin 2) (x : Config 2 n) := K n l x * ∏ i, χ (x i)
  let C := ∑ l : Fin n → Fin 2, ∫ x, |V l x|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  refine ⟨C + 1, by positivity, fun M hM f hf hs => ?_⟩
  have hfc : HasCompactSupport ⇑f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  have expand : (∫ ω, (ω f)^n ∂μ.toMeasure) =
      ∑ l : Fin n → Fin 2, mixedMoment μ (fun i =>
        componentTest (l i) (projectTest (N := 2) (l i) f)) := by
    simpa only [mixedMoment, Fin.prod_const] using!
      (mixedMoment_component (N := 2) (μ := μ) (fun _ _ => hm _ _) (fun _ : Fin n => f))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show C ≤ C + 1 from le_add_of_nonneg_right zero_le_one) (pow_nonneg hM _))
  rw [expand]
  unfold C
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  let p (i : Fin n) := projectTest (N := 2) (l i) f
  obtain ⟨hi, he⟩ := hk n l p (fun _ => hasCompactSupport_projectTest hfc _)
  have hV : Integrable (V l) := (hk n l (fun _ => χ) (fun _ => hc)).1
  rw [he, ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono hi.abs (hV.abs.mul_const _) ?_)
  intro x
  dsimp only [V]
  rw [abs_mul, abs_mul, mul_assoc, Finset.abs_prod, Finset.abs_prod,
    ← Fin.prod_const n M, ← Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => project_on_ball hM f hf hs χ hχ hχ' (l i) (x i))) (abs_nonneg _)

theorem SameLaw.power {f g : Fin n → SpinTest 2} (h : SameLaw μ f g) (i : Fin n) (m : ℕ) :
    (∫ ω, (ω (f i))^m ∂μ.toMeasure) = ∫ ω, (ω (g i))^m ∂μ.toMeasure := by
  have hx (u : Fin n → SpinTest 2) : Measurable (fun (ω : Field 2) j => ω (u j)) :=
    Measurable.of_eval fun j => (continuous_eval_const (u j)).measurable
  have hp : Measurable (fun a : Fin n → ℝ => (a i)^m) :=
    ((continuous_apply i).pow _).measurable
  have h' := congrArg (fun ρ : Measure (Fin n → ℝ) => ∫ a, (a i)^m ∂ρ) h
  simpa only [integral_map (hx f).aemeasurable hp.aestronglyMeasurable,
    integral_map (hx g).aemeasurable hp.aestronglyMeasurable] using! h'

/-- Local magnetic estimate at the actual scaling dimension, for any positive radius. -/
theorem WardMoments.local_power (hm : WardMoments μ) (hk : RepresentsCompactMoments μ K)
    (hc : ConformalLaw μ Δ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Point 2) (d M : ℝ), 0 < d → 0 ≤ M → ∀ f : SpinTest 2,
      (∀ y, ‖f y‖ ≤ M) → tsupport ⇑f ⊆ Metric.closedBall x (4*d) →
      |∫ ω, (ω f)^n ∂μ.toMeasure| ≤ C * (d^(3-Δ) * M)^n := by
  obtain ⟨C, hC, hball⟩ := moment_bound_on_ball hm hk n
  refine ⟨C, hC, fun x d M hd hM f hf hs => ?_⟩
  have hfc : HasCompactSupport ⇑f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  obtain ⟨g, hg, ha⟩ := (hc 1 (fun _ => f) (fun _ => hfc)).1 1
    (-(d⁻¹ • x)) d⁻¹ (by simp) (inv_pos.mpr hd)
  have h (y : Point 2) : g 0 y = d^(3-Δ) • f (d • y + x) := by
    have ht := ha 0 (d • y + x)
    rwa [Matrix.one_mulVec, smul_add, inv_smul_smul₀ hd.ne', add_neg_cancel_right,
      Real.inv_rpow hd.le, ← Real.rpow_neg hd.le, neg_sub] at ht
  rw [hg.power 0 n]
  apply hball _ (mul_nonneg (Real.rpow_nonneg hd.le _) hM)
  · intro y
    rw [h, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hd.le _)]
    exact mul_le_mul_of_nonneg_left (hf _) (Real.rpow_nonneg hd.le _)
  · refine closure_minimal ?_ Metric.isClosed_closedBall
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have hm' : d • y + x ∈ tsupport ⇑f := by
      by_contra h'
      apply hy
      rw [h, image_eq_zero_of_notMem_tsupport h', smul_zero]
    have ht := Metric.mem_closedBall.mp (hs hm')
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hd.le, mul_comm 4] at ht
    exact le_of_mul_le_mul_left ht hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

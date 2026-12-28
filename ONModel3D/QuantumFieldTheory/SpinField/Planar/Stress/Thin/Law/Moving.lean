module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Moment
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Weak convergence of finite vectors of moving observations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

open OrderedPhase Laplace
open scoped BoundedContinuousFunction ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ}
    {μ : FieldLaw 1} {C : ℝ} {f : SpinTest 1}

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded pow_integral_le)

variable {m : ℕ}

theorem Row.bounded_reading (r : Row ν s q μ C) (n : ℕ) (f : SpinTest 1) :
    Bounded (fun σ => grid ν (s n) (q n) σ f) := by
  simp only [grid_apply, reading]
  exact (r.control.bounds _ (r.width n)).bounded_read _ _

theorem Row.mean_norm (r : Row ν s q μ C) (n : ℕ) (f : SpinTest 1) :
    (∫ σ, |grid ν (s n) (q n) σ f| ∂ν.toMeasure) ≤ Real.sqrt (variance C) * sampleSeminorm 1 f := by
  have h := pow_integral_le (r.bounded_reading n f).abs (fun _ => abs_nonneg _)
    ν.toMeasure 2
  simp only [sq_abs] at h
  have hu := sq_scaled r.control (r.width n) (r.positive n) f
  have hg : Continuous (fun ω : SpinField.Field 1 => (ω f)^2) := (continuous_eval_const f).pow 2
  rw [law, ProbabilityMeasure.toMeasure_map, integral_map
    (measurable_grid (r.control.bounds _ (r.width n)) _).aemeasurable hg.aestronglyMeasurable] at hu
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (apply_nonneg _ _))
  rw [mul_pow, Real.sq_sqrt (variance_nonneg (r.control.bounds 1 le_rfl).nonneg)]
  exact h.trans hu

def vector (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ) (v : Fin m → SpinTest 1)
    (σ : SpinConfiguration 2) : Fin m → ℝ := fun i => grid ν s q σ (v i)

theorem Row.measurable_vector (r : Row ν s q μ C) (n : ℕ) (v : Fin m → SpinTest 1) :
    Measurable (vector ν (s n) (q n) v) :=
  Measurable.of_eval fun i => (r.bounded_reading n (v i)).meas

theorem Row.test (r : Row ν s q μ C) (n : ℕ) (v w : Fin m → SpinTest 1)
    (F : (Fin m → ℝ) →ᵇ ℝ) {L : NNReal} (hF : LipschitzWith L F) :
    dist (∫ x, F x ∂(ν.map (vector ν (s n) (q n) v)).toMeasure)
      (∫ x, F x ∂(ν.map (vector ν (s n) (q n) w)).toMeasure) ≤
      L * (Real.sqrt (variance C) * ∑ i, sampleSeminorm 1 (v i - w i)) := by
  have hi (u : Fin m → SpinTest 1) :
      Integrable (fun σ => F (vector ν (s n) (q n) u σ)) ν.toMeasure :=
    Integrable.of_bound ((F.continuous.measurable.comp
      (r.measurable_vector n u)).aestronglyMeasurable) ‖F‖
        (Eventually.of_forall fun _ => F.norm_coe_le_norm _)
  let X (i : Fin m) (σ : SpinConfiguration 2) := |grid ν (s n) (q n) σ (v i - w i)|
  have hI (i : Fin m) : Integrable (X i) ν.toMeasure :=
    (r.bounded_reading n _).abs.integrable _
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map (r.measurable_vector n v).aemeasurable F.continuous.aestronglyMeasurable,
    integral_map (r.measurable_vector n w).aemeasurable F.continuous.aestronglyMeasurable,
    Real.dist_eq, ← integral_sub (hi _) (hi _)]
  refine (abs_integral_le_integral_abs.trans ((integral_mono ((hi v).sub (hi w)).abs
    ((integrable_finsetSum Finset.univ (fun i _ => hI i)).const_mul (L : ℝ)) ?_).trans ?_))
  · intro σ
    simp only [Pi.sub_apply]
    rw [← Real.dist_eq]
    refine (hF.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.property)
    rw [dist_eq_norm]
    have hx (i) : 0 ≤ X i σ := abs_nonneg _
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hx i)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact le_trans (le_of_eq (by simp only [X, map_sub, Pi.sub_apply, vector]))
      (Finset.single_le_sum (f := fun j => X j σ) (fun j _ => hx j) (Finset.mem_univ i))
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hI i)]
  refine mul_le_mul_of_nonneg_left ?_ L.property
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => r.mean_norm n (v i - w i)

def observations (μ : FieldLaw 1) (v : Fin m → SpinTest 1) : ProbabilityMeasure (Fin m → ℝ) :=
  μ.map (fun ω i => ω (v i))

theorem Row.fixed (r : Row ν s q μ C) (v : Fin m → SpinTest 1) :
    Tendsto (fun j => ν.map (vector ν (s j) (q j) v)) atTop (𝓝 (observations μ v)) := by
  have hc : Continuous (fun (ω : SpinField.Field 1) i => ω (v i)) :=
    continuous_pi fun _ => continuous_eval_const _
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ r.converges hc).congr
  intro n
  apply Subtype.ext
  exact Measure.map_map hc.measurable (measurable_grid (r.control.bounds _ (r.width n)) _)

theorem Row.moving (r : Row ν s q μ C) {v : Fin m → SpinTest 1}
    {w : ℕ → Fin m → SpinTest 1} (hw : ∀ i, Tendsto (fun j => w j i) atTop (𝓝 (v i))) :
    Tendsto (fun j => ν.map (vector ν (s j) (q j) (w j))) atTop (𝓝 (observations μ v)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro F hF ⟨L,hL⟩
  let B : (Fin m → ℝ) →ᵇ ℝ := ⟨⟨F,hL.continuous⟩,hF⟩
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (r.fixed v) B).congr_dist ?_
  have hd (i : Fin m) :
      Tendsto (fun j => sampleSeminorm 1 (v i - w j i)) atTop (𝓝 0) := by
    have ha := ((continuous_sampleSeminorm 1).tendsto _).comp
      ((hw i).const_sub (v i))
    simpa only [Function.comp_def, sub_self, map_zero] using ha
  have hsum := ((tendsto_finsetSum Finset.univ fun i _ => hd i).const_mul
    (Real.sqrt (variance C))).const_mul (L : ℝ)
  rw [Finset.sum_const_zero, mul_zero, mul_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => dist_nonneg) fun n => r.test n v (w n) B hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end

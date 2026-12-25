module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Model
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Ring

/-! The outer coordinates of independent uniform spins are uniform on the product of the
open unit balls, moderate.md, section 四. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped ENNReal

variable {I : Type} [Fintype I] {N : ℕ+} {a b : Fin N}

private theorem pi_smul {T X : Type} [Fintype T] [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (c : ℝ≥0∞) [SigmaFinite (c • μ)] :
    Measure.pi (fun _ : T => c • μ) = c ^ Fintype.card T • Measure.pi fun _ : T => μ :=
  Measure.pi_eq fun s _ => by
    simp [Measure.pi_pi, Finset.prod_mul_distrib]

private theorem uniform_probability : IsProbabilityMeasure uniform where
  measure_univ := by
    rw [uniform, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- The open unit ball of rows. -/
private def interior (C : Type) [Fintype C] : Set (C → ℝ) := {r | ∑ k, r k ^ 2 < 1}

private theorem measurable_interior (C : Type) [Fintype C] : MeasurableSet (interior C) :=
  measurableSet_lt (Finset.measurable_fun_sum _ fun k _ => (measurable_pi_apply k).pow_const 2)
    measurable_const

private theorem restrict_uniform (C : Type) [Fintype C] :
    (Measure.pi fun _ : C => uniform).restrict (interior C) =
      (2 : ℝ≥0∞)⁻¹ ^ Fintype.card C • (volume : Measure (C → ℝ)).restrict (interior C) := by
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr two_ne_zero
  have : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    Measure.smul_finite _ h2
  have hs : interior C ⊆ Set.univ.pi fun _ => Set.Ioc (-1 : ℝ) 1 := fun r hr k _ => by
    have h1 : r k ^ 2 < 1 := (Finset.single_le_sum (f := fun k => r k ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ k)).trans_lt hr
    have h3 := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp h1)
    exact ⟨h3.1, h3.2.le⟩
  unfold uniform
  rw [pi_smul, Measure.restrict_smul, ← Measure.restrict_pi_pi, ← volume_pi,
    Measure.restrict_restrict_of_subset hs]

/-- The outer coordinates of a uniform spin are uniform on the unit ball. -/
private theorem map_spin (hab : a ≠ b) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
    (sphereLaw N).map (fun (s : Spin N) (k : Residual a b) => s.val k.val) =
      c • (Measure.pi fun _ : Residual a b => uniform).restrict (interior (Residual a b)) := by
  let B := Metric.closedBall (0 : Transverse a b) 1
  have hB0 : volume B ≠ 0 := (Metric.measure_closedBall_pos _ _ one_pos).ne'
  have hB1 : volume B ≠ ∞ := measure_closedBall_lt_top.ne
  refine ⟨(volume B)⁻¹ * 2 ^ Fintype.card (Residual a b),
    mul_ne_zero (ENNReal.inv_ne_zero.mpr hB1) (pow_ne_zero _ two_ne_zero),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hB0) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), ?_⟩
  have hr : Measurable fun (w : Disc a b) (k : Residual a b) => w.val k :=
    (PiLp.continuous_ofLp 2 _).measurable.comp measurable_subtypeVal
  have h1 : (sphereLaw N).map (fun (s : Spin N) (k : Residual a b) => s.val k.val) =
      (discLaw a b).map fun (w : Disc a b) (k : Residual a b) => w.val k := by
    rw [← (spinProj_preserving hab).map_eq, Measure.map_map hr (continuous_spinProj a b).measurable]
    rfl
  have h2 : (discVolume a b).map (fun (w : Disc a b) (k : Residual a b) => w.val k) =
      (volume : Measure (Residual a b → ℝ)).restrict (interior (Residual a b)) := by
    have h3 : (discVolume a b).map (fun (w : Disc a b) (k : Residual a b) => w.val k) =
        ((discVolume a b).map Subtype.val).map (WithLp.ofLp (p := 2)) := by
      rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable measurable_subtypeVal]
      rfl
    have h4 : Metric.closedBall (0 : Transverse a b) 1 =ᵐ[volume]
        (WithLp.ofLp (p := 2) ⁻¹' interior (Residual a b) : Set (Transverse a b)) := by
      have h5 : (WithLp.ofLp (p := 2) ⁻¹' interior (Residual a b) : Set (Transverse a b)) =
          Metric.ball 0 1 := by
        ext x
        rw [Metric.mem_ball, dist_zero_right, ← sq_lt_one_iff₀ (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq]
        rfl
      rw [h5]
      refine ae_eq_set.mpr ⟨measure_mono_null (fun x hx => ?_)
        (Measure.addHaar_sphere_of_ne_zero volume (0 : Transverse a b) one_ne_zero), ?_⟩
      · exact le_antisymm hx.1 (not_lt.mp hx.2)
      · rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
    rw [h3, discVolume, map_comap_subtypeVal measurableSet_closedBall,
      Measure.restrict_congr_set h4, ← Measure.restrict_map (PiLp.continuous_ofLp 2 _).measurable
        (measurable_interior _), (PiLp.volume_preserving_ofLp _).map_eq]
  rw [h1, discLaw, Measure.map_smul _ hr.aemeasurable, h2, restrict_uniform, smul_smul, mul_assoc,
    ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]

theorem measurable_inside (I C : Type) [Fintype I] [Fintype C] :
    MeasurableSet {z : Table I C | Inside z} := by
  simp only [Inside, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt (Finset.measurable_fun_sum _ fun k _ =>
    (measurable_pi_apply (i, k)).pow_const 2) measurable_const

/-- The outer coordinates of independent uniform spins are uniform on the product of the
unit balls. -/
theorem map_outer (hab : a ≠ b) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ (prior I N).map (outer a b) =
    c • (base I (Residual a b)).restrict {z | Inside z} := by
  obtain ⟨c, hc0, hc1, hc⟩ := map_spin hab
  have := uniform_probability
  have hm : Measurable fun (s : Spin N) (k : Residual a b) => s.val k.val :=
    .of_eval fun k => ((EuclideanSpace.proj k.val).continuous.comp
      continuous_subtypeVal).measurable
  have : IsFiniteMeasure (c • (Measure.pi fun _ : Residual a b => uniform).restrict
    (interior (Residual a b))) := Measure.smul_finite _ hc1
  have : ∀ _ : I, SigmaFinite ((sphereLaw N).map
      fun (s : Spin N) (k : Residual a b) => s.val k.val) := fun _ => by
    rw [hc]
    infer_instance
  refine ⟨c ^ Fintype.card I, pow_ne_zero _ hc0, ENNReal.pow_ne_top hc1, ?_⟩
  let e := MeasurableEquiv.curry I (Residual a b) ℝ
  have h1 : (prior I N).map (outer a b) = ((prior I N).map
      fun σ i (k : Residual a b) => (σ i).val k.val).map e.symm := by
    have h2 : Measurable fun (σ : I → Spin N) i (k : Residual a b) => (σ i).val k.val :=
      .of_eval fun i => hm.comp (measurable_pi_apply i)
    rw [Measure.map_map e.symm.measurable h2]
    rfl
  have h2 : (Measure.pi fun _ : I => Measure.pi fun _ : Residual a b => uniform).map e.symm =
      base I (Residual a b) := by
    have h := Measure.infinitePi_map_curry_symm fun (_ : I) (_ : Residual a b) => uniform
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  rw [h1, Measure.pi_map_pi fun _ => hm.aemeasurable, hc, pi_smul, Measure.map_smul _
    e.symm.measurable.aemeasurable, ← Measure.restrict_pi_pi, ← h2,
    Measure.restrict_map e.symm.measurable (measurable_inside _ _)]
  congr 3
  ext x
  simp only [Set.mem_univ_pi]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap
import Mathlib.Tactic.Ring

/-! The unnormalized anchoring window has the magnetic second-moment
scale. Its pairing with a distant spin converges in the actual field unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open Critical MeasureTheory Filter StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Equator.Window.Ramp.Budget.Trial.Relay (reading reading_apply continuous_reading offset
  offset_subset offset_nonempty)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Stress (position)
open scoped Topology

theorem anchor_square :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (b : Length.Band) (l : ℕ), 1 ≤ l → (8 : ℝ) * l * m b ≤ 1 →
      (∫ σ, (reading (offset 0 l) 1 σ 0)^2 ∂(XY.freeState b).toMeasure) ≤
        (K * leg (XY.freeState b) l)^2 := by
  obtain ⟨α, C, _, _, hC, hrow⟩ := Infrared.Panel.White.Power.rows_of_current Current.bounded_twist
  have hroot : 1 ≤ Real.sqrt C := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hC
  refine ⟨64 * Real.sqrt C, by linarith only [hroot], fun b l hl hm => ?_⟩
  have ha := hrow b b.property (8*l) (by simpa using hm)
  have hp := Infrared.Panel.White.Probe.leg_pos ha.free l
  let f := reading (offset 0 l) 1
  have hc : Continuous f := continuous_reading _ _
  have h0 : Continuous (fun σ => f σ 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hc
  have ht := Infrared.Panel.White.Probe.trial_square (o := 0) ha hl (by omega)
    (leg (XY.freeState b) l)
  rw [div_self hp.ne'] at ht
  calc
    _ ≤ ∫ σ, ‖f σ‖^2 ∂(XY.freeState b).toMeasure := by
      refine integral_mono ((h0.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((hc.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) fun σ => ?_
      have he : |f σ 0| ≤ ‖f σ‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (f σ) 0
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
    _ ≤ 4096 * C * leg (XY.freeState b) l ^ 2 := ht
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hC)]
      norm_num

theorem anchor_limit {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {P : FieldLaw 2} (h : Realization S b a z P) (hS : IsRawField S) {t : ℝ} (ht : 0 < t)
    (l : ℕ → ℕ) (y : ℕ → Site) (hl : Tendsto (fun i => (a i).val * (l i : ℝ)) atTop (𝓝 0))
    (hy : Tendsto (fun i => position (a i) (y i)) atTop (𝓝 (axisPoint t))) :
    Tendsto (fun i => (z i).val^2 *
      ∫ σ, reading (offset 0 (l i)) 1 σ 0 * (σ (y i)).val 0 ∂(XY.freeState (b i)).toMeasure)
      atTop (𝓝 (Equator.Rigid.line P t)) := by
  classical
  let F (i : ℕ) := offset 0 (l i)
  let M (i : ℕ) (x : Site) := (z i).val^2 * spinMoment (XY.freeState (b i)) ![0,0] ![y i,x]
  let T := Equator.Rigid.line P t
  choose q hq hmax using fun i =>
    Finset.exists_max_image (F i) (fun x => dist (M i x) T) (offset_nonempty 0 (l i))
  have hn (i : ℕ) : ‖q i‖ ≤ (l i : ℝ) := by
    have he : (Equator.Window.Prediction.gap 0 (q i) : ℝ) ≤ (l i : ℝ) := by
      exact_mod_cast Equator.Window.Prediction.gap_le.mpr (offset_subset 0 (l i) (hq i))
    rwa [Equator.Window.Prediction.gap_cast, dist_zero_right] at he
  have hq' : Tendsto (fun i => position (a i) (q i)) atTop (𝓝 0) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hl)
    rw [dist_zero_right]
    change ‖ConstructiveQFT.Model.Ising3D.ScalingLimit.latticePoint (a i).val (q i)‖ ≤ _
    rw [norm_sample_site]
    exact mul_le_mul_of_nonneg_left (hn i) (a i).property.le
  let w (i : ℕ) : Fin 2 → Site := ![y i, q i]
  have hw : Tendsto (fun i => position (a i) ∘ w i) atTop (𝓝 (![axisPoint t, 0] : Config 2 2)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    · exact hy
    · exact hq'
  have hM : Tendsto (fun i => M i (q i)) atTop (𝓝 T) :=
    h.moving hS ![0,0] (Matrix.injective_pair_iff_ne.mpr (axis_ne ht)) hw
  have hcard (i : ℕ) : 0 < ((F i).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (offset_nonempty 0 (l i)))
  have hmean (i : ℕ) : (z i).val^2 *
      (∫ σ, reading (offset 0 (l i)) 1 σ 0 * (σ (y i)).val 0 ∂(XY.freeState (b i)).toMeasure) =
      (∑ x ∈ F i, M i x) / (F i).card := by
    have hi (x : Site) : Integrable
        (fun σ : SpinConfiguration 2 => (σ (y i)).val 0 * (σ x).val 0)
        (XY.freeState (b i)).toMeasure :=
      ((Equator.Window.Prediction.siteTest (y i) 0).continuous.mul
        (Equator.Window.Prediction.siteTest x 0).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have he (σ : SpinConfiguration 2) :
        reading (offset 0 (l i)) 1 σ 0 * (σ (y i)).val 0 =
          1 / (F i).card * ∑ x ∈ F i, (σ (y i)).val 0 * (σ x).val 0 := by
      calc
        _ = (1 / (F i).card * ∑ x ∈ F i, (σ x).val 0) * (σ (y i)).val 0 :=
          congrArg (fun u : ℝ => u * (σ (y i)).val 0) (reading_apply (F i) 1 σ 0)
        _ = _ := by rw [← Finset.mul_sum]; ring
    simp_rw [he]
    rw [integral_const_mul, integral_finsetSum _ (fun x _ => hi x)]
    simp only [M, spinMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← Finset.mul_sum]
    ring
  have hdiff (i : ℕ) : (∑ x ∈ F i, M i x) / (F i).card - T =
      (∑ x ∈ F i, (M i x - T)) / (F i).card := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
      mul_comm ((F i).card : ℝ), mul_div_cancel_right₀ _ (hcard i).ne']
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (tendsto_iff_dist_tendsto_zero.mp hM))
  rw [hmean, Real.dist_eq, hdiff, abs_div, abs_of_pos (hcard i)]
  refine (div_le_iff₀ (hcard i)).mpr ((Finset.abs_sum_le_sum_abs ..).trans ?_)
  calc
    _ ≤ ∑ _ ∈ F i, dist (M i (q i)) T := by
      refine Finset.sum_le_sum fun x hx => ?_
      exact (Real.dist_eq _ _).symm.trans_le (hmax i x hx)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Hermite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact

/-! Tightness of all truncated scalar fields along the chosen magnetic
realization. The susceptibility estimate is valid for every finite
subset, so imposing the two walls costs no additional variance bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction

open Critical MeasureTheory Filter Set Uniqueness
open NonGaussian (betaChi)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (TemperedField)
open Window (mesh)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} (h : Realizes ν S p u Q)
  (hν : IsFreeBoundaryState betaChi ν)

def ratio (n : ℕ) :=
  (probeUnit ν S p (mesh h n)).val /
    (varianceUnit ν (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg (mesh h n)).val

theorem ratio_pos (n : ℕ) : 0 < ratio h hν n :=
  div_pos (probeUnit _ _ _ _).property (varianceUnit _ _ _).property

theorem ratio_bound (hS : IsRawField S) (hp : p ≠ 0) :
    ∃ C > (0 : ℝ), ∀ n, ratio h hν n ≤ C := by
  have hv : Vanishing (mesh h) := vanishing_reciprocal h.strict h.pos
  obtain ⟨L,_,hL,_,hcomp⟩ := probe_comparable hν hS hp
  have ht := NonGaussian.Ratio.tendsto_atBot_of_vanishing hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually ((probe_pos hν hS hp).and hcomp))
  obtain ⟨C,hC⟩ := ((Set.finite_Iic N).image (ratio h hν)).bddAbove
  refine ⟨max C L⁻¹,(inv_pos.mpr hL).trans_le (le_max_right ..),fun n => ?_⟩
  rcases le_total n N with hn | hn
  · exact (hC (mem_image_of_mem _ (show n ∈ Set.Iic N from hn))).trans (le_max_left ..)
  obtain ⟨hnorm,hlo,_⟩ := hN n hn
  refine le_trans ?_ (le_max_right ..)
  rw [ratio,probeUnit,dite_eq_left hnorm,div_eq_mul_inv,← mul_inv_rev]
  exact inv_anti₀ hL hlo

theorem column_cutoff (t : ℝ) (n : ℕ) (a : Fin (2 : ℕ+)) (σ : SpinConfiguration 2)
    (f : RealTest) :
    column h t n a σ f = ratio h hν n * cutoff ν (mesh h n) a f (sites t (u n)) σ := by
  let z := varianceUnit ν (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg
  have hc : coefficient h n = ratio h hν n * amplitude ν (meshRadius (mesh h n)) := by
    rw [← cell_volume_mul_unit (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg]
    let w := (probeUnit ν S p (mesh h n)).val
    change (mesh h n).val^3 * w = w / (z (mesh h n)).val *
      ((mesh h n).val^3 * (z (mesh h n)).val)
    rw [mul_comm _ (z (mesh h n)).val,← mul_assoc,div_mul_cancel₀ _ (z _).property.ne',mul_comm]
  rw [column_apply,cutoff_eq_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [hc,sampleCoeff]; ring

include hν

theorem column_second (hS : IsRawField S) (hp : p ≠ 0) :
    ∃ A ≥ (0 : ℝ), ∀ (t : ℝ) (n : ℕ) (a : Fin (2 : ℕ+)) (f : RealTest),
    (∫ σ, (column h t n a σ f)^2 ∂vacuum) ≤ A * (testSize f)^2 := by
  obtain ⟨C,hC,hc⟩ := ratio_bound h hν hS hp
  refine ⟨C^2 * envelopeConstant^2,by positivity,fun t n a f => ?_⟩
  have he : vacuum = ν.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (StatisticalMechanics.free_unique hν
      NonGaussian.Threshold.free_at_chi).symm
  have hv := NonGaussian.Mesh.input_of_free hν
  have hs := integral_cutoff_sq_le hv.reflected.stationary hv.positive.twoPoint_nonneg
    (mesh h n) a f (sites t (u n))
  rw [he]
  simp_rw [column_cutoff h hν t n a, mul_pow, integral_const_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (ratio_pos h hν n).le (hc n) 2) hs
    (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  rw [mul_pow,mul_assoc]

theorem column_tight (hS : IsRawField S) (hp : p ≠ 0) (t : ℝ) (a : Fin (2 : ℕ+)) :
    IsTightMeasureSet (range fun n => vacuum.map (column h t n a)) := by
  let ρ : ℕ → ProbabilityMeasure TemperedField :=
    fun n => ⟨vacuum.map (column h t n a),inferInstance⟩
  obtain ⟨A,hA,hb⟩ := column_second h hν hS hp
  have hi (n) (f : RealTest) : Integrable (fun ω => (ω f)^2) (ρ n).toMeasure := by
    have hc : Continuous (fun ω : TemperedField => (ω f)^2) := (continuous_eval_const f).pow 2
    have hm := column_continuous h t n a
    exact (integrable_map_measure hc.aestronglyMeasurable hm.measurable.aemeasurable).mpr
      ((hc.comp hm).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hc (n) (f : RealTest) : (∫ ω, (ω f)^2 ∂(ρ n).toMeasure) ≤ A * (testSize f)^2 := by
    have hf : Continuous (fun ω : TemperedField => (ω f)^2) := (continuous_eval_const f).pow 2
    change (∫ ω, (ω f)^2 ∂vacuum.map (column h t n a)) ≤ _
    rw [integral_map (column_continuous ..).measurable.aemeasurable hf.aestronglyMeasurable]
    exact hb t n a f
  obtain ⟨enc,r,henc,hr,ht⟩ := exists_hermite_encoding ρ testSize continuous_testSize A hA hi hc
  refine (ht.map r.continuous).subset ?_
  rintro _ ⟨n,rfl⟩
  refine ⟨_,mem_range_self n,?_⟩
  rw [Measure.map_map r.continuous.measurable henc,Measure.map_congr (hr n),Measure.map_id]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction

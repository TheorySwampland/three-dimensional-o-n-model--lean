module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SignedWindow
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! Nondegeneracy in the box susceptibility unit. Reflection positivity
and spin symmetry suffice at the temperature of the given law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh

open Critical MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {hg : ∀ x, 0 ≤ spinTwoPoint ν x} {F : Spacing → SpinConfiguration N → Field N}
  {a : ℕ → Spacing} {μ : FieldLaw N} {C δ : ℝ}

/-- Remove the spatial cutoff in the low-frequency inequality using
stationarity and the exact component variance of a symmetric spin. -/
theorem sampled_bound (ht : IsTranslationInvariant ν) (hs : IsSpinSymmetric ν)
    (h : LowFrequencyBound ν C δ) (hC : 0 < C)
    (hF : IsLatticeField (varianceUnit ν hg) F)
    {b : Spacing} (hb : b.val ≤ 1) {R : ℝ} (hR : 0 < R) (hd : b.val * R ≤ δ)
    (i : Fin N) (f : RealTest) :
    windowMass R (sampledTransform b f) ≤ C * (1+R^2) * (N : ℝ) *
      (∫ σ, (F b σ (componentTest i f))^2 ∂ν.toMeasure) := by
  have hlim := ((tendsto_integral_cutoff hF b i f (g := fun t => t^2) (continuous_id.pow 2)).comp
    box_tendsto).const_mul (C * (1+R^2) * (N : ℝ))
  refine windowMass_le_of_tendsto (continuous_sampledTransform b f)
    (fun j => continuous_finiteTransform b f (box j))
    (fun ξ => (tendsto_finiteTransform b f ξ).comp box_tendsto)
    (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)) hlim ?_
  filter_upwards with j
  have hb' : 0 < b.val := b.property
  have hn := meshRadius_mul_le_one hb
  have hR' : (meshRadius b : ℝ) * (b.val * R) ≤ R := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hR.le hn
  have hpos : 0 ≤ spinForm ν (box j) (sampleCoeff ν b f) := by
    rw [← lpNorm_weightedSpin_sq ht]
    exact sq_nonneg _
  simp only [Function.comp_apply, cutoff, hs.integral_weightedSpin_sq ht,
    windowMass_finiteTransform hg, mul_assoc _ (N : ℝ), mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)]
  refine (mul_le_of_le_one_left
    (mul_nonneg (susceptibility_pos hg _).le (windowMass_nonneg _ _))
    (pow_le_one₀ (by positivity) hn)).trans ?_
  refine (h _ (meshRadius_pos b) _ _ _ (mul_pos hb' hR) hd).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) hR' 2)) hC.le) hpos

/-- The same mesh giving convergence of moments works simultaneously
for the centering of vector tests and positivity on every signed window. -/
theorem nondegenerate (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ) : IsNondegenerate μ := by
  have ht : IsTranslationInvariant ν := hr.stationary
  constructor
  · have hz : magnetization ν = 0 :=
      magnetization_eq_zero_of_neg (Subtype.ext (hs (LinearIsometryEquiv.neg ℝ)).map_eq)
    intro f
    have h := (hl.2 1 (fun _ => f)).2.2
    simp only [mixedMoment, Fin.prod_univ_one, hF.integral_zero ht hz] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  intro i f hf
  obtain ⟨R,hR,hpos⟩ := exists_windowMass_pos hf
  have hC : 0 < fejerConstant * 36 := mul_pos fejerConstant_pos (by norm_num)
  have hb : Tendsto (fun j => (a j).val * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using (show Tendsto (fun j => (a j).val) atTop (𝓝 0) from ha).mul_const R
  refine pos_of_mul_pos_right (a := fejerConstant * 36 * (1+R^2) * (N : ℝ))
    (hpos.trans_le ?_) (by positivity)
  refine windowMass_le_of_tendsto (continuous_windowTransform f)
    (fun j => continuous_sampledTransform (a j) f) (tendsto_sampledTransform ha f)
    (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
    ((hF.power_tendsto hl _ 2).const_mul _) ?_
  filter_upwards [Tendsto.eventually_le_const zero_lt_one ha,
    hb.eventually_le_const (by norm_num : (0:ℝ) < 1/3)] with j hj hj'
  exact sampled_bound ht hs (lowFrequency_of_reflection hr hs hg) hC hF hj hR hj' i f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Compensation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The error from the corrected forecast is bounded by the
square of the total variation in a conjugate Lebesgue norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open MeasureTheory
open Recovery.Separation.Boundary (Markov)
open scoped ENNReal

variable {Ω ι : Type*} [Fintype ι] {U V J : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] {μ : Measure Ω}

def rowDistance (a b : ι → ℝ) : ℝ := ∑ i, |a i-b i|

private theorem rowDistance_bound {a b : ι → ℝ}
    (ha : ProbabilityRow a) (hb : ProbabilityRow b) :
    rowDistance a b ≤ 2 := by
  calc
    _ ≤ ∑ i, (a i+b i) :=
      Finset.sum_le_sum fun i _ => by
        simpa only [abs_of_nonneg (ha.1 i),abs_of_nonneg (hb.1 i)] using abs_sub (a i) (b i)
    _ = 2 := by rw [Finset.sum_add_distrib,ha.2,hb.2]; norm_num

private theorem rowPair_measurable (M : ι → ι → ℝ) {A B : Ω → ι → ℝ}
    (hA : ∀ i, AEStronglyMeasurable (fun ω => A ω i) μ)
    (hB : ∀ i, AEStronglyMeasurable (fun ω => B ω i) μ) :
    AEStronglyMeasurable (fun ω => rowPair M (A ω) (B ω)) μ :=
  Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => ((hA i).mul aestronglyMeasurable_const).mul (hB j)

private theorem lpNorm_formula {F : Ω → ℝ} (hF : AEStronglyMeasurable F μ)
    {p : ℝ} (hp : 0 < p) :
    lpNorm F (ENNReal.ofReal p) μ = (∫ ω, ‖F ω‖^p ∂μ) ^ (1/p) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne' (by simp) hF,
    ENNReal.toReal_ofReal hp.le,one_div]

theorem compensation_bound [IsProbabilityMeasure μ] (h : Markov μ V U J)
    (hU : U ≤ m) (hV : V ≤ m)
    (M : ι → ι → ℝ) (hMs : ∀ i j, M i j = M j i) (hM : ∀ i j, |M i j| ≤ 1)
    {e f : Ω → ι → ℝ} (he : ∀ᵐ ω ∂μ, ProbabilityRow (e ω))
    (hf : ∀ᵐ ω ∂μ, ProbabilityRow (f ω))
    (hme : ∀ i, AEStronglyMeasurable[V] (fun ω => e ω i) μ)
    (hmf : ∀ i, AEStronglyMeasurable[U] (fun ω => f ω i) μ)
    {Z : Ω → ℝ} (hZ : AEStronglyMeasurable[U] Z μ) (hZ2 : MemLp Z 2 μ)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hZp : MemLp Z (ENNReal.ofReal p) μ) :
    |∫ ω, Z ω * (rowPair M (predictedRow μ J e ω) (predictedRow μ J e ω) -
      correctedPair M (e ω) (f ω)) ∂μ| ≤
      lpNorm Z (ENNReal.ofReal p) μ *
        lpNorm (fun ω => rowDistance (predictedRow μ J e ω) (f ω)) (ENNReal.ofReal (2*q)) μ ^ 2 := by
  rw [quadratic_compensation h hU hV M hMs he hf hme hmf hZ hZ2]
  let a := predictedRow μ J e
  let d (ω : Ω) := rowDistance (a ω) (f ω)
  let W (ω : Ω) := rowPair M (a ω-f ω) (a ω-f ω)
  have ha := predicted_simplex h.le he (fun i => (hme i).mono hV)
  have ham (i : ι) : AEStronglyMeasurable (fun ω => a ω i) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.mono h.le
  have hdiff (i : ι) : AEStronglyMeasurable (fun ω => (a ω-f ω) i) μ :=
    (ham i).sub ((hmf i).mono hU)
  have hd : AEStronglyMeasurable d μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => by
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hdiff i).norm
  have hW := rowPair_measurable M hdiff hdiff
  have hd0 (ω : Ω) : 0 ≤ d ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd2 : ∀ᵐ ω ∂μ, d ω ≤ 2 := by
    filter_upwards [ha,hf] with ω hw₁ hw₂
    exact rowDistance_bound hw₁ hw₂
  have hdBound (s : ℝ≥0∞) : MemLp (fun ω => d ω^2) s μ := by
    refine MemLp.of_bound (hd.pow _) 4 ?_
    filter_upwards [hd2] with ω hw
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (hd0 ω) hw 2).trans_eq (by norm_num)
  have hdom2 : MemLp (fun ω => ‖Z ω‖ * d ω^2) 2 μ :=
    hZ2.norm.fun_mul (hdBound ∞)
  have hdom : Integrable (fun ω => ‖Z ω‖ * d ω^2) μ := hdom2.integrable (by norm_num)
  have hpoint (ω : Ω) : ‖Z ω * W ω‖ ≤ ‖Z ω‖ * d ω^2 := by
    rw [norm_mul,Real.norm_eq_abs (W ω)]
    exact mul_le_mul_of_nonneg_left ((rowPair_abs M hM (a ω-f ω) (a ω-f ω)).trans_eq
      (by simp only [d,rowDistance,Pi.sub_apply,pow_two])) (norm_nonneg _)
  have hWZ : Integrable (fun ω => Z ω * W ω) μ :=
    Integrable.mono' hdom (hZ2.aestronglyMeasurable.mul hW) (.of_forall hpoint)
  rw [← Real.norm_eq_abs]
  refine ((norm_integral_le_integral_norm _).trans
    (integral_mono_ae hWZ.norm hdom (.of_forall hpoint))).trans ?_
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hb := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (.of_forall fun _ => norm_nonneg _)
    (.of_forall fun _ => sq_nonneg _) hZp.norm (hdBound (ENNReal.ofReal q))
  rw [lpNorm_formula hZp.aestronglyMeasurable hp,lpNorm_formula hd (by positivity : 0 < 2*q)]
  refine hb.trans_eq ?_
  have hw (ω : Ω) : (d ω^2)^q = ‖d ω‖^(2*q) := by
    rw [Real.norm_of_nonneg (hd0 ω),← Real.rpow_natCast_mul (hd0 ω)]
    norm_num
  simp_rw [hw]
  have hbase : 0 ≤ ∫ ω, ‖d ω‖ ^ (2*q) ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_mul_natCast hbase]
  congr 2
  field_simp [hq.ne']
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end

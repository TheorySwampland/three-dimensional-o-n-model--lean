module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Channel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Clipping an exterior magnetic product changes its wall pairing by
its uniformly bounded exterior second moment divided by the threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim

open Critical Filter MeasureTheory NonGaussian Stress Stress.Fixed
open QFTInfra.Foundation
open Stress.Fixed.Construction
open Stress.Multiple.Expansion.Window (Block)
open Equator.Rigid (axialUnit)
open scoped Topology

def clip (T x : ℝ) : ℝ := max (-T) (min T x)

private theorem abs_sub_clip_le {T : ℝ} (hT : 0 < T) (x : ℝ) :
    |x - clip T x| ≤ x ^ 2 / T := by
  by_cases hlo : x < -T
  · rw [clip, min_eq_right (by linarith), max_eq_left hlo.le,
      abs_of_nonpos (sub_nonpos.mpr hlo.le)]
    apply (le_div_iff₀ hT).mpr
    nlinarith only [mul_nonneg hT.le (show 0 ≤ -x - T by linarith), sq_nonneg (x + T), sq_nonneg T]
  by_cases hhi : T < x
  · rw [clip, min_eq_left hhi.le, max_eq_right (by linarith),
      abs_of_nonneg (sub_nonneg.mpr hhi.le)]
    apply (le_div_iff₀ hT).mpr
    nlinarith only [mul_nonneg hT.le (show 0 ≤ x - T by linarith), sq_nonneg (x - T), sq_nonneg T]
  · rw [clip, min_eq_right (le_of_not_gt hhi), max_eq_right (le_of_not_gt hlo), sub_self, abs_zero]
    exact div_nonneg (sq_nonneg _) hT.le

/-- A fixed clipping threshold controls the pairing error all along the
fine-mesh tail. The inner tests only require a common free prediction bound. -/
theorem eventually_bound {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing}
    {r : ℕ → ℕ} {R M : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hr : Tendsto r atTop atTop) (hrScale : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R))
    (hR : R < 1 / 64) (X : ∀ i, Wall.Test (r i))
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M)
    (b : Block) (hb : b.compact) (hout : ∀ j y, y ∈ tsupport ⇑(b.f j) → 1 < radius y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ i in atTop,
      let P := sample S (axialUnit hν) (a i) b
      |(∫ σ, (X i).val σ * P σ ∂ν.toMeasure) -
        ∫ σ, (X i).val σ * clip T (P σ) ∂ν.toMeasure| ≤ ε := by
  obtain ⟨D, hD, hd⟩ := Gap.Report.outside_control hν Current.bounded_twist
  obtain ⟨B, hB, hmoment⟩ := second_moment hν hS hp ha hl hrScale hR b hb hout
  have hM : 0 ≤ M := by
    obtain ⟨i, hi⟩ := hx.exists
    exact (prediction_nonneg _ _).trans hi
  have hsmall : ∀ᶠ i in atTop, 16 * ((a i).val * (r i : ℝ)) < 1 :=
    (hrScale.const_mul (16 : ℝ)).eventually_lt_const (by nlinarith only [hR])
  filter_upwards [eventually_ge_atTop (max 1 (D * M * B / ε))] with T hstage
  have hT : 0 < T := zero_lt_one.trans_le ((le_max_left _ _).trans hstage)
  have hT' : D * M * B ≤ ε * T :=
    by
      have ht := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hstage)
      simpa only [mul_comm T ε] using ht
  filter_upwards [hr.eventually hd, hr.eventually_ge_atTop 1, hmoment, hsmall, hx]
    with i hi hri hmi hsi hxi
  obtain ⟨q, hq, hqo⟩ := hi
  let P := sample S (axialUnit hν) (a i) b
  let C : Observable := fun σ => clip T (P σ)
  let H : Observable := P - C
  have hp' : Continuous P := sample_continuous hS (a i) hb
  have hc : Continuous C := continuous_const.max (continuous_const.min hp')
  have hH := IsBoundedObservable.of_continuous (hp'.sub hc)
  have hPdep : DependsOn P (box (8 * r i) : Set Site)ᶜ := sample_dependsOn hS hb hout hsi
  have hdep : DependsOn H {y | y - (0 : Site) ∉ box (8 * r i)} := by
    intro σ τ he
    have hpσ := hPdep fun y hy => he y (show y - (0 : Site) ∉ box (8 * r i) by
      rw [sub_zero]
      exact hy)
    change P σ - clip T (P σ) = P τ - clip T (P τ)
    rw [hpσ]
  have hprice := hq.estimate hν hri (X i).property.1 (X i).property.2 hH hdep
  have hdiff : (∫ σ, (X i).val σ * P σ ∂ν.toMeasure) -
      ∫ σ, (X i).val σ * clip T (P σ) ∂ν.toMeasure =
      ∫ σ, (X i).val σ * H σ ∂ν.toMeasure := by
    rw [← integral_sub
      (((X i).property.1.mul (IsBoundedObservable.of_continuous hp')).integrable ν)
      (((X i).property.1.mul (IsBoundedObservable.of_continuous hc)).integrable ν)]
    exact integral_congr_ae (.of_forall fun σ => (mul_sub _ _ _).symm)
  have hqT : (∫ σ, |H σ| ∂q.toMeasure) ≤ B / T := by
    have hRHS : Integrable (fun σ => P σ ^ 2 / T) q.toMeasure :=
      ((hp'.pow 2).div_const T).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine (integral_mono (hH.integrable q).abs hRHS fun σ => abs_sub_clip_le hT (P σ)).trans ?_
    rw [integral_div]
    exact div_le_div_of_nonneg_right (hmi q hqo) hT.le
  change |(∫ σ, (X i).val σ * P σ ∂ν.toMeasure) -
    ∫ σ, (X i).val σ * clip T (P σ) ∂ν.toMeasure| ≤ ε
  rw [hdiff]
  have hz (σ : SpinConfiguration 2) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext y
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  simp only [hz] at hprice
  refine hprice.trans ?_
  calc
    _ ≤ (D * M) * (B / T) := mul_le_mul
      (mul_le_mul_of_nonneg_left hxi hD.le) hqT
      (integral_nonneg fun _ => abs_nonneg _) (mul_nonneg hD.le hM)
    _ = D * M * B / T := (mul_div_assoc _ _ _).symm
    _ ≤ ε := (div_le_iff₀ hT).mpr hT'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chart.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Density
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A common exceptional set of ratios suffices for the physical
mean. The positive time mass recovers integrability on the ratio
space itself from the tested product limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Filter MeasureTheory Set Real
open Loop
open Potential (cutoff cutoff_range)
open scoped Topology ENNReal

variable {η : ℝ × ℝ → ℝ} {ρ : ProbabilityMeasure ℝ} {T C : ℝ} {n : ℕ}
    {F : ℝ → ℝ → ℝ} {J : ℝ → ℝ} {t : ℕ → ℝ}

theorem label_ae (hw : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch)
    {P : ℝ → Prop} (he : {κ | ¬ P κ}.Countable) :
    ∀ᵐ κ ∂(Probe.distribution hw hn).toMeasure, P κ := by
  obtain ⟨c,_,hc⟩ := Probe.dominated hw hn hs
  rw [ae_iff]
  exact le_antisymm ((hc _).trans_eq (by
    rw [smul_apply,smul_eq_mul,he.measure_zero volume,mul_zero])) bot_le

theorem test_limit (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hm : 0 < Ratio.mass T n)
    (hi : ∀ i, Integrable (fun z => cutoff T n z.1 *
      F (Probe.inner (t i) z) (Probe.scale (t i) z)) (Probe.product ρ T))
    (hb : ∀ R r, 0 < r → r < R → R < 2*r → |F R r| ≤ C)
    (hl : ∀ᵐ κ ∂ρ.toMeasure, ∀ u : ℝ,
      Tendsto (fun i => F (κ*exp (t i+u)) (exp (t i+u))) atTop (𝓝 (J κ))) :
    Integrable J ρ.toMeasure ∧
      Tendsto (fun i => Probe.test ρ T n (t i) F) atTop
        (𝓝 (Ratio.mass T n * ∫ κ, J κ ∂ρ.toMeasure)) := by
  let f (i : ℕ) (z : ℝ × ℝ) :=
    cutoff T n z.1 * F (Probe.inner (t i) z) (Probe.scale (t i) z)
  let g (z : ℝ × ℝ) := cutoff T n z.1 * J z.2
  have hl' : ∀ᵐ z ∂Probe.product ρ T, Tendsto (fun i => f i z) atTop (𝓝 (g z)) :=
    (Measure.quasiMeasurePreserving_snd.ae hl).mono fun z hz => (hz z.1).const_mul _
  have hf (i : ℕ) : AEStronglyMeasurable (f i) (Probe.product ρ T) :=
    (hi i).aestronglyMeasurable
  have hh (i : ℕ) : ∀ᵐ z ∂Probe.product ρ T, ‖f i z‖ ≤ C := by
    filter_upwards [Probe.supports hρ T] with z hz
    have hr : 0 < Probe.scale (t i) z := exp_pos _
    have hk := cutoff_range T n z.1
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hk.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hk.2).trans (hb _ _ hr ?_
      (mul_lt_mul_of_pos_right hz.2.2 hr))
    simpa only [one_mul,Probe.inner] using mul_lt_mul_of_pos_right hz.2.1 hr
  have hg : Integrable g (Probe.product ρ T) := by
    refine (integrable_const C).mono' (aestronglyMeasurable_of_tendsto_ae _ hf hl') ?_
    filter_upwards [hl',ae_all_iff.mpr hh] with z hz hu
    exact le_of_tendsto' hz.norm hu
  constructor
  · have hz := hg.integral_prod_right.const_mul (Ratio.mass T n)⁻¹
    refine hz.congr (.of_forall fun κ => ?_)
    dsimp only [g]
    rw [integral_mul_const,← intervalIntegral.integral_of_le hT,← mul_assoc]
    change (Ratio.mass T n)⁻¹ * Ratio.mass T n * J κ = J κ
    rw [inv_mul_cancel₀ hm.ne',one_mul]
  have h := tendsto_integral_of_dominated_convergence (fun _ => C) hf (integrable_const C) hh hl'
  have he : (∫ z, g z ∂Probe.product ρ T) = Ratio.mass T n * ∫ κ, J κ ∂ρ.toMeasure := by
    rw [Ratio.mass,intervalIntegral.integral_of_le hT]
    exact integral_prod_mul (cutoff T n) J
  rw [he] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

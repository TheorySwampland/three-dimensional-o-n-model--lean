module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Reweight.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Partition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuous tests with values in the unit interval suffice. On those
tests the two projected wall weights can be replaced by their original
sources. One approximation sequence works for both critical laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.DoubleComparison

open MeasureTheory Filter NonGaussian StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction.WallGate (approx)
open NonGaussian.Threshold (betaChi_pos)
open Thermal.Ring (radius)
open Wall (Observable vacuum)
open scoped Topology

variable {B K n : ℕ} {p : Wall.Pair} {d C : ℝ}

private theorem rewrite_weight (p : Wall.Pair) (B K : ℕ) (d : ℝ)
    (f : SpinConfiguration 2 → ℝ) :
    (∫ σ, (Wall.nearScale B K d * p.front σ) * (Wall.farScale B d * p.back σ) * f σ ∂vacuum) =
      weight B K d * ∫ σ, p.product σ * f σ ∂vacuum := by
  rw [← integral_const_mul, ← Wall.scale_eq]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  unfold Wall.Pair.product
  ring

theorem of_continuous (h : ∀ f : Observable, DependsOn f (annulus B K n : Set Site) →
    (∀ σ, 0 ≤ f σ) → weight B K d * (∫ σ, p.product σ * f σ ∂vacuum) ≤
      C * ∫ σ, f σ ∂(region (cutBox B K n) K (radius B K n) betaChi_pos.le).toMeasure) :
    DoubleComparison p B K n d C := by
  intro f hf hd hn hb
  obtain ⟨M, hM⟩ := hb
  let μ := region (cutBox B K n) K (radius B K n) betaChi_pos.le
  have hobs : Stress.Fixed.IsBoundedObservable f :=
    ⟨hf, M, fun σ => (abs_of_nonneg (hn σ)).le.trans (hM σ)⟩
  obtain ⟨R, g, hc, hl, hR, h₁, h₂⟩ := approx (XY.freeState betaChi) μ hobs hd
  have ht : Tendsto (fun j => ∫ σ, p.product σ * |g j σ| ∂vacuum) atTop
      (𝓝 (∫ σ, p.product σ * f σ ∂vacuum)) := by
    refine tendsto_integral_of_dominated_convergence (fun σ => ‖p.product σ‖ * R)
      (fun j => (p.product_measurable.mul (hc j).abs.measurable).aestronglyMeasurable)
      (p.product_integrable.norm.mul_const R) ?_ ?_
    · exact fun j => .of_forall fun σ => by
        rw [norm_mul, Real.norm_eq_abs |g j σ|, abs_abs]
        exact mul_le_mul_of_nonneg_left (hR j σ) (norm_nonneg _)
    · filter_upwards [h₁] with σ hσ
      simpa only [abs_of_nonneg (hn σ)] using hσ.abs.const_mul (p.product σ)
  have hu : Tendsto (fun j => ∫ σ, |g j σ| ∂μ.toMeasure) atTop (𝓝 (∫ σ, f σ ∂μ.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => R)
      (fun j => (hc j).abs.aestronglyMeasurable) (integrable_const R) ?_ ?_
    · exact fun j => .of_forall fun σ => by
        simpa only [Real.norm_eq_abs, abs_abs] using hR j σ
    · exact h₂.mono fun σ hσ => by simpa only [abs_of_nonneg (hn σ)] using hσ.abs
  rw [rewrite_weight]
  exact le_of_tendsto_of_tendsto' (ht.const_mul _) (hu.const_mul _) fun j =>
    h ⟨_, (hc j).abs⟩ (fun _ _ he => congrArg abs (hl j he)) (fun _ => abs_nonneg _)

/-- The critical input can be stated with the unprojected source
pairing and the ordinary finite-volume free law. The same constant
works in both formulations. -/
theorem iff_source (hg : Wall.Geometry p B K n) :
    DoubleComparison p B K n d C ↔
    ∀ f : Observable, DependsOn f (annulus B K n : Set Site) →
      (∀ σ, f σ ∈ Set.Icc (0 : ℝ) 1) →
        weight B K d * (∫ σ, p.source σ * f σ ∂vacuum) ≤
          C * ∫ σ, f σ ∂(XY.freeLaw betaChi (cutBox B K n)).toMeasure := by
  have hΛ := (band_annulus hg).trans (annulus_subset hg)
  have hr (f : Observable) (hd : DependsOn f (annulus B K n : Set Site)) :
      (∫ σ, p.source σ * f σ ∂vacuum) = ∫ σ, p.product σ * f σ ∂vacuum :=
    p.middle (H := f) (hd.mono (annulus_region hg))
  constructor
  · intro h f hd hf
    have hv := h f f.continuous.measurable hd (fun σ => (hf σ).1) ⟨1, fun σ => (hf σ).2⟩
    rw [rewrite_weight, region_critical hΛ] at hv
    rw [hr f hd]
    exact hv
  · intro h
    apply of_continuous
    intro f hd hn
    let M := ‖f‖ + 1
    have hm : 0 < M := by unfold M; positivity
    let g : Observable := ⟨fun σ => f σ / M, f.continuous.div_const M⟩
    have hdep : DependsOn g (annulus B K n : Set Site) :=
      fun _ _ hστ => congrArg (· / M) (hd hστ)
    have hunit (σ : SpinConfiguration 2) : g σ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (hn σ) hm.le, (div_le_one hm).mpr ?_⟩
      exact (le_abs_self _).trans ((f.norm_coe_le_norm σ).trans
        (le_add_of_nonneg_right zero_le_one))
    have htest := h g hdep hunit
    rw [hr g hdep] at htest
    simp only [g, ContinuousMap.coe_mk, ← mul_div_assoc, integral_div] at htest
    rw [region_critical hΛ]
    exact (div_le_div_iff_of_pos_right hm).mp htest

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.DoubleComparison

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Reweight.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Partition

/-! A common exponential change of density transfers a bounded
nonnegative test comparison. The only extra factor comes from the
ratio of the two normalizing integrals. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open MeasureTheory NonGaussian StatisticalMechanics PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Thermal.Ring (radius)
open Ring.Lattice (band state shift continuous_shift)
open XY.Current (mem_internal)

theorem shift_depends (K R : ℕ) (b : ℝ) :
    DependsOn (shift K R b) (band K R : Set Site) := by
  intro σ τ h
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨hx, hy⟩ := mem_internal.mp he
  rw [h _ hx, h _ hy]

namespace DoubleComparison

variable {B K n : ℕ} {p : Wall.Pair} {C D b d : ℝ}

theorem nonneg (h : DoubleComparison p B K n d C) : 0 ≤ C := by
  have ht := h (fun _ => 1) measurable_const (fun _ _ _ => rfl)
    (fun _ => zero_le_one) ⟨1, fun _ => le_rfl⟩
  rw [integral_const, probReal_univ, one_smul, mul_one] at ht
  apply le_trans _ ht
  apply integral_nonneg
  intro σ
  have hn := p.front_nonneg σ
  have hf := p.back_nonneg σ
  unfold Wall.nearScale Wall.farScale Ring.inner
  positivity

private theorem reweighted (μ : Measure (SpinConfiguration 2)) (g f : SpinConfiguration 2 → ℝ) :
    (∫ σ, f σ ∂μ.tilted g) = (∫ σ, f σ * Real.exp (g σ) ∂μ) / ∫ σ, Real.exp (g σ) ∂μ := by
  rw [integral_tilted, ← integral_div]
  apply integral_congr_ae
  filter_upwards with σ
  rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm]

private theorem ratio {A Y Z W : ℝ} (h : A ≤ C * Y) (hc : 0 ≤ C) (hy : 0 ≤ Y)
    (hz : 0 < Z) (hw : 0 < W) (hr : W ≤ D * Z) : A / Z ≤ C * D * (Y / W) := by
  rw [← mul_div_assoc, div_le_div_iff₀ hz hw]
  exact (mul_le_mul h hr hw.le (mul_nonneg hc hy)).trans_eq (by ring)

/-- The annular test is allowed to depend on the new coupling. -/
theorem heated (h : DoubleComparison p B K n d C) (hg : Wall.Geometry p B K n) (hb : 0 ≤ b)
    (hz : (∫ σ, Real.exp (shift K (radius B K n) b σ)
      ∂(region (cutBox B K n) K (radius B K n) betaChi_pos.le).toMeasure) ≤
      D * ∫ σ, Real.exp (shift K (radius B K n) b σ) ∂(XY.freeState betaChi).toMeasure)
    {f : SpinConfiguration 2 → ℝ} (hf : Measurable f)
    (hd : DependsOn f (annulus B K n : Set Site)) (hn : ∀ σ, 0 ≤ f σ)
    (hM : ∃ M : ℝ, ∀ σ, f σ ≤ M) :
    (∫ σ, (Wall.nearScale B K d * p.front σ) * (Wall.farScale B d * p.back σ) * f σ
      ∂(state K (radius B K n) b).toMeasure) ≤
      C * D * ∫ σ, f σ ∂(region (cutBox B K n) K (radius B K n) hb).toMeasure := by
  let R := radius B K n
  have he := (continuous_shift K R b).rexp
  have hs := (shift_depends K R b).mono (show (band K R : Set Site) ⊆ annulus B K n from
    band_annulus hg)
  obtain ⟨M, hm⟩ := hM
  obtain ⟨U, hu⟩ := isCompact_univ.bddAbove_image he.continuousOn
  have htest := h (fun σ => f σ * Real.exp (shift K R b σ)) (hf.mul he.measurable)
    (fun _ _ hστ => congrArg₂ (· * ·) (hd hστ) (congrArg Real.exp (hs hστ)))
    (fun σ => mul_nonneg (hn σ) (Real.exp_pos _).le)
    ⟨M * U, fun σ => mul_le_mul (hm _) (hu ⟨σ, Set.mem_univ _, rfl⟩)
      (Real.exp_pos _).le ((hn σ).trans (hm σ))⟩
  rw [state, ProbabilityMeasure.coe_mk, region_tilt ((band_annulus hg).trans (annulus_subset hg)) hb,
    reweighted, reweighted]
  refine ratio ?_ h.nonneg (integral_nonneg fun σ => mul_nonneg (hn σ) (Real.exp_pos _).le)
    (integral_exp_pos (he.integrable_of_hasCompactSupport (.of_compactSpace _)))
    (integral_exp_pos (he.integrable_of_hasCompactSupport (.of_compactSpace _))) hz
  simpa only [mul_assoc] using htest

end DoubleComparison

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

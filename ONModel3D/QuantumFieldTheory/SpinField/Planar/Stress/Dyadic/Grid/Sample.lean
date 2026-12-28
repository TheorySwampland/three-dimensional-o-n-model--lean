module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Sample

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel

/-! # Uniform controls for a general continuous cell profile -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open QFTInfra.Foundation


variable {ν μ : Grid.Law} {k ℓ u C D : ℝ} {r : ℕ} {f : C(Point 2, ℝ)}

def sampleVariance (k C : ℝ) := 27 * (2 * Real.sqrt (k ^ 3) * C) ^ 2

theorem cellForm_bound (ν : Grid.Law) (k ℓ : ℝ) (hu : u ≤ 2)
    (hb : ∀ y, |f y| ≤ C) (z : Point 2) (x : Site) :
    |cellForm ν k ℓ u z x f| ≤
      2 * Real.sqrt (k ^ 3) * C * Grid.normalization ν ℓ := by
  have hi := norm_setIntegral_le_of_norm_le_const_ae (μ := volume)
    Response.Cell.compact_cube.measure_lt_top (.of_forall fun t =>
      (Real.norm_eq_abs _).le.trans (hb (cellArgument k ℓ z x t)))
  rw [Real.norm_eq_abs, Response.Cell.cube_mass, mul_one] at hi
  have hu' := Real.sqrt_le_iff.mpr ⟨(by norm_num : (0 : ℝ) ≤ 2), hu.trans (by norm_num)⟩
  have hn : 0 ≤ Grid.normalization ν ℓ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  change |Real.sqrt u * Real.sqrt (k ^ 3) * Grid.normalization ν ℓ *
    (∫ t in Response.Cell.cube, f (cellArgument k ℓ z x t))| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity :
    0 ≤ Real.sqrt u * Real.sqrt (k ^ 3) * Grid.normalization ν ℓ)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu' (Real.sqrt_nonneg _)) hn) hi
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem cellForm_support (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ 1)
    {z : Point 2} {x : Site} (hw : cellForm ν k ℓ u z x f ≠ 0) :
    ‖Grid.embed x - z‖ ≤ ℓ / 2 := by
  by_contra! h
  apply hw
  change cellFactor ν k ℓ u *
    (∫ t in Response.Cell.cube, f (cellArgument k ℓ z x t)) = 0
  refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_)
  by_contra he
  have hy := hs _ he
  rw [cellArgument, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ k / ℓ),
    div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < ℓ), one_mul] at hy
  have ht' := Response.Cell.displacement ht 1
  rw [one_smul, abs_one] at ht'
  have hn : ‖Grid.embed x - z‖ ≤ ‖Grid.embed x + t - z‖ + ‖t‖ := by
    rw [show Grid.embed x - z = Grid.embed x + t - z - t by abel]
    exact norm_sub_le _ _
  nlinarith [mul_le_mul_of_nonneg_right hk (norm_nonneg (Grid.embed x + t - z))]

theorem variance_sample (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ 1)
    (hC : 0 ≤ C) (hb : ∀ y, |f y| ≤ C) (z : Point 2) (s : Finset Site) :
    Signal.variance ν s (fun x => cellForm ν k ℓ u z x f) ≤ sampleVariance k C := by
  classical
  let w := fun x => cellForm ν k ℓ u z x f
  let t := s.filter (fun x => w x ≠ 0)
  rw [Grid.variance_trim]
  rcases t.eq_empty_or_nonempty with ht | ⟨x₀, hx₀⟩
  · change Signal.variance ν t w ≤ _
    simp only [ht, Signal.variance, Finset.sum_empty, sampleVariance]
    positivity
  have hn (x : Site) (hx : x ∈ t) : ‖Grid.embed x - z‖ ≤ ℓ / 2 :=
    cellForm_support hk hℓ hs (Finset.mem_filter.mp hx).2
  refine Signal.variance_le_of_box (x₀ := x₀) hν (by linarith : 1 ≤ ℓ)
    (by positivity : 0 ≤ 2 * Real.sqrt (k ^ 3) * C) ?_
    (fun x _ => cellForm_bound ν k ℓ hu hb z x)
  intro x hx
  apply Grid.mem_box_floor (by linarith : 0 ≤ ℓ)
  rw [← Grid.norm_embed, Grid.embed_sub, ← sub_sub_sub_cancel_right (Grid.embed x) (Grid.embed x₀) z]
  exact (norm_sub_le _ _).trans ((add_le_add (hn x hx) (hn x₀ hx₀)).trans_eq (by ring))

theorem controlled_sample (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (hμ : Grid.Input ν r μ)
    (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ 1) (hC : 0 ≤ C) (hb : ∀ y, |f y| ≤ C)
    (z : Point 2) (i : Fin 2) :
    Posterior.Controlled μ (Signal.rate (sampleVariance k C)) (max 2 (sampleVariance k C))
      ⇑(sample ν r k ℓ u z i f) :=
  Posterior.controlled_field hν (variance_sample hν hk hℓ hu hs hC hb z (box r))
    (Finset.Subset.refl _) hμ i

theorem controlled_sample_div (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (hμ : Grid.Input ν r μ)
    (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ 1) (hC : 0 ≤ C) (hD : 0 < D)
    (hb : ∀ y, |f y| ≤ D * C) (z : Point 2) (i : Fin 2) :
    Posterior.Controlled μ (Signal.rate (sampleVariance k C)) (max 2 (sampleVariance k C))
      (fun σ => sample ν r k ℓ u z i f σ / D) := by
  have hs' (y) (hy : (D⁻¹ • f) y ≠ 0) : ‖y‖ ≤ 1 :=
    hs y (right_ne_zero_of_mul hy)
  have hb' (y) : |(D⁻¹ • f) y| ≤ C := by
    rw [ContinuousMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hD)]
    exact (inv_mul_le_iff₀ hD).mpr (hb y)
  have h := controlled_sample hν hk hℓ hu hμ hs' hC hb' z i
  rw [map_smul] at h
  simpa only [div_eq_inv_mul] using! h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation
end

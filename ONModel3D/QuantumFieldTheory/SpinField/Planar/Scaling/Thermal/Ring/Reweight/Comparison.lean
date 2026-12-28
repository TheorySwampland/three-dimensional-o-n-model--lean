module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Central

/-! A comparison at criticality on bounded tests of the spins in the
crossing annulus. The test contains no auxiliary bond variables.
This annulus contains every modified bond and lies between the walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open MeasureTheory NonGaussian StatisticalMechanics PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Thermal.Ring (inner radius)
open Ring.Lattice (band band_subset mem_band)
open Wall (Geometry)

/-- A comparison of unnormalized wall-weighted critical expectations
with the critical free law on the doubly cut volume. -/
def DoubleComparison (p : Wall.Pair) (B K n : ℕ) (d C : ℝ) : Prop :=
  ∀ f : SpinConfiguration 2 → ℝ, Measurable f → DependsOn f (annulus B K n : Set Site) →
    (∀ σ, 0 ≤ f σ) → (∃ M : ℝ, ∀ σ, f σ ≤ M) →
    (∫ σ, (Wall.nearScale B K d * p.front σ) * (Wall.farScale B d * p.back σ) * f σ
      ∂(XY.freeState betaChi).toMeasure) ≤
      C * ∫ σ, f σ ∂(region (cutBox B K n) K (radius B K n) betaChi_pos.le).toMeasure

variable {B K n : ℕ} {p : Wall.Pair}

theorem band_annulus (hg : Geometry p B K n) :
    band K (radius B K n) ⊆ annulus B K n := by
  have hB : 1 ≤ B := Nat.le_trans (by decide : 1 ≤ 9) hg.collar
  have hk : K * radius B K n ≤ n := by
    exact_mod_cast (show (K : ℝ) * radius B K n ≤ n by
      linarith only [hg.fits.outside, Nat.cast_nonneg (α := ℝ) n])
  intro x hx
  refine Finset.mem_filter.mpr ⟨Critical.Cut.box_subset
    (hk.trans ((Nat.le_mul_of_pos_left _ hB).trans (Nat.le_succ _))) (band_subset _ _ hx), ?_⟩
  have hv := div_le_self (show 0 ≤ inner B K * n from
    mul_nonneg (Ring.inner_pos hg.collar hg.size).le (Nat.cast_nonneg _)) (Nat.one_le_cast.mpr hB)
  linarith only [hv, inner_small hg, (mem_band.mp hx).1, Nat.cast_nonneg (α := ℝ) (radius B K n)]

theorem annulus_region (hg : Geometry p B K n) : (annulus B K n : Set Site) ⊆ p.region := by
  intro x hx
  obtain ⟨hbox, hlow⟩ := Finset.mem_filter.mp hx
  rw [Wall.Pair.region, hg.near, hg.far]
  refine ⟨Critical.Cut.box_subset (Wall.large_bound hg.collar hg.fits) hbox, fun hin => ?_⟩
  have hB : 0 < (B : ℝ) := Nat.cast_pos.mpr (lt_trans (by decide) hg.collar)
  have ht := Ring.inner_pos hg.collar hg.size
  have hf := Nat.floor_le (by positivity : 0 ≤ inner B K / (4 * B : ℝ) * n)
  have hs : (1 : ℝ) ≤ ⌊inner B K / (4 * B : ℝ) * n⌋₊ := by exact_mod_cast hg.steps
  have hh := Critical.mem_box_norm.mp hin
  rw [Wall.small, Nat.cast_sub hg.steps, Nat.cast_one] at hh
  have he : inner B K * n / B = 4 * (inner B K / (4 * B : ℝ) * n) := by ring
  linarith only [hs, hf, hh, he, hlow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
end

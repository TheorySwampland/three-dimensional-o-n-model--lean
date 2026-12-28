module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Bound

/-! Algebra of error bounds when the threshold for the lattice index
may depend on the positive report spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology


/-- For each small spacing the same power bound holds eventually in n. -/
def Error (F : ℝ → ℕ → ℝ) : Prop :=
  ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, |F h n| ≤ C * h ^ ε

theorem tendsto_spacing : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  nhdsWithin_le_nhds

theorem positive : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin

theorem small : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ≤ 1 := tendsto_spacing.eventually_le_const zero_lt_one

namespace Error

variable {F G : ℝ → ℕ → ℝ}

theorem add (hf : Error F) (hg : Error G) : Error (fun h n => F h n + G h n) := by
  obtain ⟨C, ε, hC, hε, h₁⟩ := hf
  obtain ⟨D, δ, hD, hδ, h₂⟩ := hg
  refine ⟨C+D, min ε δ, add_pos hC hD, lt_min hε hδ, ?_⟩
  filter_upwards [positive, small, h₁, h₂] with h hp hs hm hn
  filter_upwards [hm, hn] with n hu hv
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (hu.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp hs (min_le_left ..)) hC.le))
    (hv.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp hs (min_le_right ..)) hD.le)))

theorem neg (hf : Error F) : Error (fun h n => -F h n) := by
  simpa only [Error, abs_neg] using hf

theorem sub (hf : Error F) (hg : Error G) : Error (fun h n => F h n - G h n) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem congr (hf : Error F) (he : ∀ h n, F h n = G h n) : Error G :=
  (show F = G from funext fun h => funext (he h)) ▸ hf

theorem of_tendsto {f : ℕ → ℝ} {x : ℝ} (hf : Tendsto f atTop (𝓝 x)) :
    Error (fun _ n => f n - x) := by
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  filter_upwards [positive] with h hh
  filter_upwards [Metric.tendsto_nhds.mp hf h hh] with n hn
  rw [Real.rpow_one, one_mul, ← Real.dist_eq]
  exact hn.le

theorem tendsto_limit (hf : Error F) (l : ℝ → ℝ)
    (hlim : ∀ᶠ h in 𝓝[>] (0 : ℝ), Tendsto (F h) atTop (𝓝 (l h))) :
    Tendsto l (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, ε, _, hε, he⟩ := hf
  have ht := (tendsto_spacing.rpow_const (Or.inr hε.le)).const_mul C
  rw [Real.zero_rpow hε.ne', mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [he, hlim] with h hh hh'
  rw [Real.norm_eq_abs]
  exact le_of_tendsto hh'.abs hh

end Error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse
end

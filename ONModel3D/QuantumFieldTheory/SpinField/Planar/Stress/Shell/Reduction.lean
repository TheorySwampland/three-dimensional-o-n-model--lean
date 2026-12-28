module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Regularize

/-!
# Reduction to continuous probes

Resample the entire source support only once. The new probe is
continuous, still has negligible support, and gives the same mirror
and wall predictions at each fixed positive fraction of the distance.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


open Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem detects_of_trial (hν : IsFreeBoundaryState betaChi ν)
    (ht : ∀ {n r : ℕ → ℕ} {X : ℕ → Observable}, Trial ν n r X →
      Tendsto (fun j => prediction (X j) (n j)) atTop (𝓝 0)) : Detects ν := by
  intro n r X hn hX hs hr hb hm
  let Y (j : ℕ) := gibbsAverage (box (r j)) (X j)
  have hy (j : ℕ) : Continuous (Y j) := continuous_gibbsAverage (hX j) (hs j)
  have hu (j : ℕ) : DependsOn (Y j) (box (r j + 1) : Set Site) := by
    have hs' := (hs j).mono (Finset.coe_subset.mpr (Cut.box_subset (Nat.le_succ _)))
    have hv := wall_dependsOn (Nat.succ_pos (r j)) (hX j).1 hs'
    exact hv.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hd : Trial ν n (fun j => r j + 1) Y := by
    refine ⟨hn, hy, hu, small_add_one hn hr, ?_, ?_⟩
    · intro k hk
      have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hkg : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
      obtain ⟨C, hc⟩ := hb _ (inv_pos.mpr hk') (inv_lt_one_of_one_lt₀ hkg)
      refine ⟨C, ?_⟩
      have hk₀ : 0 < k := by omega
      filter_upwards [hc, small_div hn hr hk₀] with j hj hr'
      rw [floor_reciprocal _ hk₀] at hj
      exact (prediction_resample (hX j) hr').trans_le hj
    · have h := hm ((4 : ℕ) : ℝ)⁻¹ (by norm_num) (by norm_num)
      apply h.congr'
      filter_upwards [small_div hn hr (by decide : 0 < 4)] with j hj
      rw [floor_reciprocal _ (by decide : 0 < 4)]
      exact (mirror_resample hν hj (hX j) (hs j)).symm
  apply (ht hd).congr'
  filter_upwards [small_add_one hn hr 1] with j hj
  exact prediction_resample (hX j) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Smooth.Margin

/-! A compact block can be compared to the product of the positive
stereographic densities, even when its constituent windows overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth

open Finset
open QFTInfra.Foundation (Config Point)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (mass)
open Chain.Scale.Report.Gain.Joining.Spherical
open Pressure.Hard (weight_pos density jacobian)
open scoped Classical

variable {b : Block} {y : Config 2 b.n}

theorem mass_support (h : mass b.f y ≠ 0) (j : Fin b.n) :
    y j ∈ tsupport ⇑(b.f j) :=
  subset_tsupport _ (Function.mem_support.mpr (prod_ne_zero_iff.mp h _ (mem_univ j)))

theorem mass_continuous (b : Block) : Continuous (mass b.f) :=
  continuous_finsetProd _ fun j _ => (b.f j).continuous.comp (continuous_apply j)

theorem mass_bound (hb : b.compact) :
    ∃ C ≥ (0:ℝ), ∀ y, |mass b.f y| ≤ C * Pressure.Hard.weight y := by
  have hd : Continuous density := by
    unfold density jacobian
    exact continuous_const.mul
      ((Atlas.unit_smooth.continuous.comp (continuous_id.sub continuous_const)).pow 3)
  have hw : Continuous (Pressure.Hard.weight (n := b.n)) :=
    continuous_finsetProd _ fun j _ => hd.comp (continuous_apply j)
  have hc := (mass_continuous b).div hw (fun y => (weight_pos y).ne')
  have hs := isCompact_pi_infinite (s := fun i => tsupport ⇑(b.f i)) hb
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 C,le_max_left _ _,fun y => ?_⟩
  by_cases hz : mass b.f y = 0
  · rw [hz,abs_zero]
    exact mul_nonneg (le_max_left _ _) (weight_pos _).le
  have he : ‖mass b.f y / Pressure.Hard.weight y‖ ≤ C := hC y (mass_support (b := b) hz)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (weight_pos y),div_le_iff₀ (weight_pos y)] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_pos y).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth
end

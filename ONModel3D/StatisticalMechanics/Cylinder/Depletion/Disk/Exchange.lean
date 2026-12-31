module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk.Field
import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk.Result
import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path.Result

/-! A nonnegative decreasing test of the amplitudes remaining after
the field path is bounded in expectation by the same test of an
untouched transverse coordinate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk

open LeeYang (prior)

theorem compare {N : ℕ+} {β : ℝ} {b : Fin N} (hβ : 0 < β) (hb : b ≠ 0) :
    Exchange N β b := by
  intro I _ _ _ p h hh j F hF hF₀ hanti
  rw [integral_charge hb β p h j hF]
  refine le_trans ?_ (source_le hb β p h j hF hF₀)
  refine div_le_div_of_nonneg_right ?_ (LeeYang.partition_pos Sign.continuous_action).le
  have hu := continuous_weight (Sign.interaction β p) b
  exact Depletion.Path.compare (μ := prior I N) (c := fun _ => h)
    (Sign.interaction_symm β p) (Sign.interaction_nonneg hβ.le p)
    (fun _ => hh.le) hu (fun _ => (Real.exp_pos _).le)
    continuous_abs_axis (Depletion.continuous_coord b) axis_mem (coord_mem b)
    hF hanti (fun l _ _ hf hg => exchange hb hu (weight_congr _ _) l hf hg) j

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk

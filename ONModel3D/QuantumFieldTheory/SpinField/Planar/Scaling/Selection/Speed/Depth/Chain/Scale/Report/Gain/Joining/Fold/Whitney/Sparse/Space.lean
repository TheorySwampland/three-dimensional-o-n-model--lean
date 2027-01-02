module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Source

/-! Every fixed multiple of a shorter logarithmic window fits in the source. This also accommodates the auxiliary layers of a path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Filter Asymptotics Real Meet
open scoped Topology Classical

variable {l : Filter ℕ} {w a A₀ : ℕ → ℝ} {T : ℕ → ℕ} {D B : ℕ}
    {X : Type} [NormedAddCommGroup X] {d : ℕ → X}

open Magnetic.Word.Track (Long)

theorem space (hw : PositiveScale l w) (ha : PositiveScale l a)
    (hr : Weight.Room l w A₀ T) (h : ∀ᶠ s in l, w s ≤ a s) (D : ℕ) :
    Long l (depth a D) T := by
  intro B
  filter_upwards [hr.interior (B*(D+1)+2),hw.pos,h,hw.large,ha.upper_depth D]
    with s hs hp hh hw' ha'
  have hv : window a s ≤ window w s :=
    sub_le_sub_left (Real.log_le_log hp hh) _
  refine le_trans ?_ hs
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (lower_depth ..)
  push_cast
  rw [add_mul _ 2, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (ha'.trans (mul_le_mul_of_nonneg_left hv (by positivity))) (Nat.cast_nonneg _))
    (le_mul_of_one_le_right (by norm_num) hw')

theorem root_space (hw : PositiveScale l w) (hr : Weight.Room l w A₀ T) (D : ℕ) :
    Long l (depth (rootScale w) D) T :=
  space hw (root_pos hw) hr (dominates hw (isBigO_refl _ _)) D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end

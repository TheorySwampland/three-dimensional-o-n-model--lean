module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Space

/-! Evaluate the source at the next visit with the inverse image of the original scale. Both paths then have the very same integer length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Filter Asymptotics Real Meet
open scoped Topology Classical

variable {l : Filter ℕ} {w a A₀ : ℕ → ℝ} {T : ℕ → ℕ} {D B : ℕ}
    {X : Type} [NormedAddCommGroup X] {d : ℕ → X}

open Magnetic.Word.Track (Long)

def previous (w : ℕ → ℝ) := fun s => rootScale w (s-1)

theorem pred_tendsto (hw : PositiveScale l w) (hr : Depth.Reserve l w) :
    Tendsto (fun s => s-1) l l := by
  have h : Depth.move (-1) = fun s => s-1 := by
    funext s
    unfold Depth.move
    omega
  exact h ▸ hr.move hw (-1)

theorem previous_pos (hw : PositiveScale l w) (hr : Depth.Reserve l w) :
    PositiveScale l (previous w) :=
  ⟨(pred_tendsto hw hr).eventually (root_pos hw).pos,
    (root_pos hw).zero.comp (pred_tendsto hw hr)⟩

theorem previous_ge (hw : PositiveScale l w) (hr : Depth.Reserve l w)
    (hn : (fun s => w (s+1)) =O[l] w) :
    ∀ᶠ s in l, w s ≤ previous w s := by
  filter_upwards [(pred_tendsto hw hr).eventually (dominates hw hn),
    dominates hw (isBigO_refl _ _)] with s hs hh
  cases s with
  | zero => exact hh
  | succ s => exact hs

theorem previous_space (hw : PositiveScale l w) (hr : Depth.Reserve l w)
    (hn : (fun s => w (s+1)) =O[l] w) (hT : Weight.Room l w A₀ T) (D : ℕ) :
    Long l (depth (previous w) D) T :=
  space hw (previous_pos hw hr) hT (previous_ge hw hr hn) D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.NarrowGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A uniform linear surcharge in the number of vertices of the original local graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

open Finset Network Network.Flow Network.Volume
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical

open Slot (Local ValidLocal)

variable {κ : Type} {F : Frame κ} {u s : ℝ} {a : Spacing}


theorem small_size (hF : 1 ≤ F.protect) (hu : u < 1/2) (hs : s ≤ 1)
    (ha : a.val ≤ s) (ht : ∃ l : ℤ, a.val = F.period^l) :
    ∃ C ≥ (0:ℝ), ∀ w : Local F u, ∀ hw : Plain w.val,
      Slot.size F (small (zero_le_one.trans hF) w hs a ha ht hw).val ≤
        Slot.size F w.val + (w.val.1:ℝ)*C := by
  refine ⟨gapRate F.ratio.val * extra s a,
    mul_nonneg (gapRate_pos _).le (extra_nonneg hs ha),?_⟩
  intro w hw
  have hc : count w.val.2 = 0 := sum_eq_zero fun i _ => hw i
  have hc' : count (shrink s a w.val).2 = 0 := sum_eq_zero fun _ _ => rfl
  rw [small_val,Slot.size,Slot.size,hc,hc']
  change 1 + (w.val.1:ℝ) + (↑(0:ℕ):ℝ) +
    gapRate F.ratio.val * gaps (shrink s a w.val).2 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left (narrow_gap w hF hu hs ha)
    (gapRate_pos F.ratio.val).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end

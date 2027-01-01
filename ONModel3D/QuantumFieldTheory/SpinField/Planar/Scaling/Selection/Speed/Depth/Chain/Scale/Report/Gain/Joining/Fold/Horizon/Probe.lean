module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Position

/-! A logarithmically moving probe retains the full time and space allowances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon

open Filter Asymptotics Real
open Meet (PositiveScale window)
open Meet.Trajectory (Position)
open scoped Classical

namespace Wide

variable {w J a : ℕ → ℝ} {R S : ℕ → ℕ} {g l : Filter ℕ}
    (h : Wide g l w J a R S)
include h

theorem moving_time (i : Position l a) :
    window a =o[l] fun s => (R (move (i.val s) s):ℝ) := by
  obtain ⟨H,hH⟩ := locate h.active i
  refine isLittleO_iff.mpr fun δ hδ => ?_
  filter_upwards [hH,h.shifted H δ⁻¹,h.active.large] with s hi hs ha
  rw [Real.norm_of_nonneg (zero_le_one.trans ha),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (inv_mul_le_iff₀ hδ).mp (hs _ hi)

theorem moving_space (i : Position l a) (B : ℕ) :
    ∀ᶠ s in l, ⌈exp (B*window a s)⌉₊ ≤ S (move (i.val s) s) := by
  obtain ⟨H,hH⟩ := locate h.active i
  filter_upwards [hH,h.bounded_fit (Shift.Scale.bounded_radius h.active B) H] with s hi hs
  exact hs _ hi

end Wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon
end

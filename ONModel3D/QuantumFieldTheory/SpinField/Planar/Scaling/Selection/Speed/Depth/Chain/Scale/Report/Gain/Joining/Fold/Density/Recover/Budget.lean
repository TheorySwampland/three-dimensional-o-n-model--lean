module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Window

/-! Pay the spatial loss once for the whole cylinder in the prescribed box. The cost is independent of the number of translated centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover

open Filter
open Meet (PositiveScale)
open Actual.Ancestor.Shift.Scale (radius bounded_radius constant)
open Scope (scale exact_window)
open Density.Transfer (extent)
open Real (exp)

theorem budget {l : Filter ℕ} {j : ℕ → ℕ} (ha : PositiveScale l (scale j))
    (b a M : ℕ) :
    ∃ D : ℕ, ∀ᶠ s in l, exp (-(D:ℝ)*j s)*(1+extent b (j s))^a ≤ exp (-(M:ℝ)*j s) := by
  have hu := ((constant ha zero_le_one).add (bounded_radius ha b) ha).pow a
  obtain ⟨D,hD⟩ := Terminal.threshold hu one_pos M
  refine ⟨D,?_⟩
  filter_upwards [hD D le_rfl] with s hs
  rw [mul_comm]
  simpa only [radius,exact_window,extent,Nat.cast_mul,one_mul,neg_mul] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover
end

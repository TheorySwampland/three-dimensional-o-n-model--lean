module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Far.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Aperture
import Mathlib.Tactic.Linarith

/-! The same band window also leaves clearance one at the moving insertion. Thus a single ordinary insertion test works at both the near and distant reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Far

open MeasureTheory Network Network.Flow Filter
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Grid (edge band)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {u : ℝ} {m : ℕ} {a b : Spacing}
    (H : Halo F u b m) (hb : b.val ≤ 1)
    (hu : u < 1/2) (ha : a.val ≤ 1)
    (hp : ∃ p : ℤ, b.val = F.period^p) (hr : ∃ p : ℤ, a.val = F.period^p)

namespace Halo

include hb ha in
theorem head_le : (H.aperture a).val ≤ H.inner.val :=
  (mul_le_of_le_one_right H.zoom.property.le ha).trans
    (mul_le_of_le_one_right H.inner.property.le hb)

theorem cleared : Seed.Clearance (H.window hb hu ha hp hr) := by
  constructor
  · intro x
    rw [Window.head,Window.aperture]
    change ‖H.zoom.val • x.val‖ + (H.aperture a).val < _
    rw [norm_smul_of_nonneg H.zoom.property.le]
    have he := mul_le_mul (show H.zoom.val ≤ H.inner.val from
      mul_le_of_le_one_right H.inner.property.le hb) (bounds x).2.le
      (norm_nonneg _) H.inner.property.le
    exact lt_of_le_of_lt (add_le_add he (H.head_le hb ha))
      (by
        have h := H.inside
        rw [mul_add] at h
        exact lt_trans (add_lt_add_right (show H.inner.val < H.inner.val * 2 from
          lt_mul_of_one_lt_right H.inner.property (by norm_num)) _) h)
  intro x j hj
  cases j using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ i =>
    change (H.aperture a).val + H.inner.val*u ≤ ‖H.zoom.val • x.val-0‖
    rw [sub_zero]
    have ht := mul_le_of_le_one_right H.inner.property.le (show u ≤ 1 by linarith)
    linarith only [H.head_le hb ha,H.separated x,ht]

end Halo

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Far
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Bound.Weight
import Mathlib.Tactic.Linarith

/-! The half-width on the physical frame also pays for the moving exponents in the compact moment estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.CutWidths

open Critical Network
open Letter.Period.Magnetic.Placement (loss)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {a m k : ℕ} {σ Δ : ℝ} (w : CutWidths a σ) {κ : Type} {F : Flow.Frame κ}

theorem admissible (hk : 0 < k) (hp : width m = (3^a)^k)
    (h : F.period = (width m:ℝ)) (hs : 0 < σ) (hd : 0 < Δ)
    (hu : Δ + 4 * σ < 3/2) :
    Letter.Period.Magnetic.Initial.Admissible F w.inner (Δ+σ) := by
  refine ⟨Δ,σ,le_trans ?_ (w.grade hk hp h),by linarith,by linarith,?_⟩
  · have hb := Letter.Period.Magnetic.Placement.loss_nonneg F zero_le_one
    unfold loss at hb ⊢
    rw [one_mul] at hb
    exact mul_le_mul_of_nonneg_right w.strict.le hb
  rw [add_sub_cancel_left,abs_of_pos hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.CutWidths
end

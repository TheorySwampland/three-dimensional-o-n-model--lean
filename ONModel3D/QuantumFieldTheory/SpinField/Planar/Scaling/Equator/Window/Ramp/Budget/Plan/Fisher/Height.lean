module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Risk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Mask
import Mathlib.Tactic.Ring

/-! # Changing the common precision of the panel

Old white labels may use sites of the new panel. They coincide with
its new labels only at finitely many heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

open MeasureTheory Finset StatisticalMechanics

def panel (W : Finset Site) (a s : ℝ) : Panel := ⟨W, fun _ => (1+s) * a⟩

theorem distinct (D : Finset White.Tag) (W : Finset Site) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ s : ℝ, Disjoint D (panel W a s).read.toRight := by
  let B := D.image (fun j => j.2 / a - 1)
  filter_upwards [B.countable_toSet.ae_notMem volume] with s hs
  apply disjoint_left.mpr
  intro j hj he
  rw [panel_tags] at he
  obtain ⟨x,_,rfl⟩ := mem_image.mp he
  refine hs (mem_image.mpr ⟨_,hj,?_⟩)
  change (1+s) * a / a - 1 = s
  rw [mul_div_cancel_right₀ _ ha.ne']
  ring

theorem curve_input (X a : ℝ) (W : Finset Site) (s : ℝ) :
    Shell.Fisher.curve (color W) (speed W X a) (speed W X a) s = input X (panel W a s) := by
  funext i σ
  change Real.sqrt (a / X + s * (a / X)) * Channel.signal i.1.val σ i.2 =
    Real.sqrt ((1+s) * a / X) * Channel.signal i.1.val σ i.2
  rw [add_mul, one_mul, add_div, mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher
end

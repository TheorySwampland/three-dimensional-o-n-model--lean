module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Scope

/-! On the genuine restricted graph record every positive exterior coefficient annihilates tests whose tracked support stays inside the registered sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior

open Finset Network Network.Flow
open Acceleration.Start (damp)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {B : ℝ} {η θ : Wide} {X : Finset Site} (D : Record F W η θ B X)
variable {V : Type} [MeasurableSpace V] {C : ℝ} {Y : Finset Site}
    (L : Record F V η θ C Y)
    (φ : W → V) (hφ : Measurable φ) (hG : ∀ w, L.graph (φ w) = D.graph w)

variable {D L φ} {locations : V → Finset Site} {inner : W → Finset Site}
    {Z : Finset Site} (h : Scope L D locations inner φ Z)
    (hD : D.Natural) (hL : L.Natural)

def within (L : Record F V η θ C Y) (locations : V → Finset Site) (Z : Finset Site)
    (f : space L) := ∀ a, Inside locations Z (valueAt L a f)

theorem correction_inside (m : ℕ) (hm : 0 < m) (f : space L)
    (hf : within L locations Z f) : correction D L φ h.measurable h.graph hD hL m f = 0 := by
  refine restricted _ _ _ (P := within L locations Z) ?_ ?_ m hm f hf
  · intro i x hx a w hw
    rw [step_at]
    exact h.outside a a.property.1.le a.property.2 i _ (hx a) w hw
  intro i x hx
  refine ext D fun a w => ?_
  rw [step_at,origin_pre,origin_at,step_at]
  exact (h.run a a.property.1.le a.property.2 i _ (hx a) w).symm

theorem correction_congr (m : ℕ) (hm : 0 < m) (f g : space L)
    (hf : ∀ (a : Band η θ) w, ¬locations w ⊆ Z → valueAt L a f w = valueAt L a g w) :
    correction D L φ h.measurable h.graph hD hL m f =
      correction D L φ h.measurable h.graph hD hL m g := by
  rw [← sub_eq_zero,← map_sub]
  refine correction_inside h hD hL m hm _ fun a w hw => ?_
  rw [map_sub]
  change Table.eval w (valueAt L a f - valueAt L a g) = 0
  rw [map_sub,Table.eval_apply,Table.eval_apply,hf a w hw,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior
end

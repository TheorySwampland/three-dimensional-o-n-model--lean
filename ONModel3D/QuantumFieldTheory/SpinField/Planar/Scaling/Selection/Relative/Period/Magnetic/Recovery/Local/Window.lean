module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Average


/-! An insertion window may use a smaller common coordinate frame.
The integration variable always remains in the original coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Network Network.Flow Module
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {u q v s : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a : Spacing}


structure Window (F : Network.Flow.Frame κ) (q u : ℝ) (k : ℕ)
    (S : Set (Point 2)) (a : Spacing) where
  zoom : Spacing
  period : ∃ p : ℤ, zoom.val = F.period^p
  center : Fin k → Point 2
  scale : Fin k → Spacing
  layout : S → Layout F q u (k+1)
  head : ∀ y, (layout y).center 0 = zoom.val • y.val
  tail : ∀ y (i : Fin k), (layout y).center i.succ = center i
  aperture : ∀ y, ((layout y).scale 0).val = zoom.val*a.val
  fixed : ∀ y (i : Fin k), (layout y).scale i.succ = scale i
  measurable : MeasurableSet S
  finite : volume S < ⊤

def Gap.window (h : Gap L q S a) : Window F q u k S a where
  zoom := ⟨1,one_pos⟩
  period := ⟨0,(zpow_zero _).symm⟩
  center := L.center
  scale := L.scale
  layout := h.layout
  head y := (one_smul ℝ y.val).symm
  tail _ _ := rfl
  aperture _ := (one_mul a.val).symm
  fixed _ _ := rfl
  measurable := h.measurable
  finite := h.finite

namespace Window

variable (h : Window F q u k S a)

def scales : Fin (k+1) → Spacing :=
  Fin.cons ⟨h.zoom.val*a.val,mul_pos h.zoom.property a.property⟩ h.scale

theorem motion : Motion h.layout h.scales := by
  constructor
  · intro y i
    cases i using Fin.cases with
    | zero => exact Subtype.ext (h.aperture _)
    | succ i => exact h.fixed _ _
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [h.head]
    exact (measurable_subtypeVal : Measurable (fun x : S => x.val)).const_smul h.zoom.val
  | succ i =>
    simp only [h.tail]
    exact measurable_const

variable (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (x : Fin (k+1) → Mass F q)

theorem dominated :
    Dominated (region S) (fun y => (h.layout y).product η hA hq x)
      (fun _ => tariff F h.scales η.val * ∏ i, ‖x i‖) := by
  let := finite_region h.measurable h.finite
  exact h.motion.dominated η hA hq x

def insert : Mass F u := (a.val^3)⁻¹ • (h.dominated η hA hq x).integral

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end

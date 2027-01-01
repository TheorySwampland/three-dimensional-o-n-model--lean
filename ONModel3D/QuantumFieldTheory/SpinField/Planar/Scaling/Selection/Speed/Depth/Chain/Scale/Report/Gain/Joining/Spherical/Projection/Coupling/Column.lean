module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Template

/-! The ordinary frame and the measured frame have identical lists
of endpoints. The column can therefore be opened over the measured
indices without any change in coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Finset Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell Space)
open MarkStep.Top (Bonds)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {δ K u s τ : ℝ} {ρ t : Spacing} {w y : Flow.Family} {n m b : ℕ}

open Network.Flow.Slot (Local)
open Calibration.High

def Placed (G : Frame κ) (u : ℝ) (e : Ends κ) :=
  ∀ j, Slot.ValidLocal G u ((e.inner j).at e.unit Frame.unit)

theorem placed (p : Slot.Placement F' u) (he : F.ends = F'.ends) :
    Placed F' u F.ends := by
  rw [he]
  exact p.localWord

def label (p : Slot.Placement F' u) (he : F.ends = F'.ends) (j : Fin F.ends.count) :
    Local F' u := ⟨F.lowWord j,placed p he j⟩

theorem label_atom (p : Slot.Placement F' u) (he : F.ends = F'.ends)
    (a : ℝ) (η : Wide) (j : Fin F.ends.count) :
    Calibration.High.atom a η (label p he j) = Slot.point η (label p he j) :=
  Calibration.High.atom_unmarked _ _ _ (sum_eq_zero fun i _ => F.lowWord_plain j i)

variable [Fintype κ]

theorem column (p : Slot.Placement F' u) (he : F.ends = F'.ends)
    (a : ℝ) (η : Wide) (v : κ → ℝ) :
    p.column η v = ∑ k, v k • ∑ j, F.ends.right k j • Calibration.High.atom a η (label p he j) := by
  have hx : ∀ (e : Ends κ), e = F'.ends → ∀ h : Placed F' u e,
      p.column η v = ∑ k, v k • ∑ j, e.right k j •
        Slot.point η (⟨(e.inner j).at e.unit Frame.unit,h j⟩ : Local F' u) := by
    rintro e rfl h
    exact p.column_apply η v
  simp only [label_atom]
  exact hx _ he (placed p he)

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

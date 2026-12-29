module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Envelope

/-! A force record uses every smaller width and every positive height.
The inserted zero anchors its supremum independently of the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Variation

variable {S : Finset Sweep.Site → ℝ} {b K r A : ℝ}

def forceSet (S : Finset Sweep.Site → ℝ) (r : ℝ) :=
  insert 0 {x : ℝ | ∃ u ∈ Ioc 0 r, ∃ H > (0:ℝ),
    x = u * (stripGap S u + Force.F S u H (u/4))}

def cost (S : Finset Sweep.Site → ℝ) (r : ℝ) := sSup (forceSet S r)

def total (S : Finset Sweep.Site → ℝ) (r : ℝ) := Wedge.budget S r + cost S r

def Rough (S : Finset Sweep.Site → ℝ) : Prop :=
  ∃ C ≥ (0:ℝ), ∀ r > (0:ℝ), ∀ H > (0:ℝ),
    r * (stripGap S r + Force.F S r H (r/4)) ≤ C * (1 + Real.log (2+r))

theorem cost_le (_hr : 0 < r) (hA : 0 ≤ A)
    (ha : ∀ u ∈ Ioc 0 r, ∀ H > (0:ℝ),
      u * (stripGap S u + Force.F S u H (u/4)) ≤ A) :
    cost S r ≤ A := by
  have h₀ : 0 ∈ forceSet S r := mem_insert _ _
  apply csSup_le ⟨_,h₀⟩
  rintro x (rfl | ⟨u,hu,H,hH,rfl⟩)
  · exact hA
  exact ha u hu H hH

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope
end

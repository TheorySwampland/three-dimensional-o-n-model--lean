module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Definition

/-! Compare each rotated measured arc directly with the union of its two endpoint caps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Real
open Loop.Ratio (radius)
open Bow (Bounds Listed Requires Readout)
open Reading (roll)

def ArcListed (t : ℝ × ℝ → ℝ) (h s : ℝ) :=
  Listed t (fun z => roll s (Physical.arc 0 h (radius z))) ∧
    Listed t (fun z => Bow.join z z.1 s (s+h))

def Arc (F : Readout) (t : ℝ × ℝ → ℝ) : Prop :=
  ∃ D > (0:ℝ), ∃ σ > (0:ℝ), ∃ ε > (0:ℝ), ∀ h ∈ Ioc (0:ℝ) ε, ∀ s : ℝ,
    ArcListed t h s → Bounds (D*h^(1+σ)) fun z =>
      F z (roll s (Physical.arc 0 h (radius z))) - F z (Bow.join z z.1 s (s+h))

theorem requires_arc (h s : ℝ) : Requires (fun t => ArcListed t h s) := by
  unfold ArcListed
  exact (Requires.listed _).and (Requires.listed _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end

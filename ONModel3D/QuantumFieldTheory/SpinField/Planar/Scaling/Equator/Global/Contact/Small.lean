module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Short

/-! Restore the logarithmic scale and bound the straight arm
uniformly in the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M α : ℝ}

theorem small_of (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hf : Inner.FlipInvariant S) (hα : 0 < α) (h : Shoulder.Estimate S .curved α) :
    Small S α := by
  obtain ⟨δ,K,hδ,hu,hK,ha⟩ := short_of hs he hf hα h
  refine ⟨δ,K,hδ,hu,hK,?_⟩
  intro t v hv hv'
  rw [Tube.arm,mul_comm]
  exact ha.excess_le hs (Real.exp_pos t) hv hv'

theorem unit_of (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hf : Inner.FlipInvariant S) (hα : 0 < α) (h : Shoulder.Estimate S .curved α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, Tube.arm S 1 t ≤ K :=
  (small_of hs he hf hα h).unit hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end

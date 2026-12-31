module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Row

/-! The zero test on each localized row proves validity of the token after
recording its position. No hypothesis about the exterior graph is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Network Network.Flow Acceleration
open Acceleration.Start (chart)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X : Finset Site} {η θ : Wide}

namespace Bare

variable (h : η.val < θ.val) (hB : 1 ≤ B)
    (P : ∀ (_ : Wide) (j : ℕ), Start.Local.Row F u r X (B^(j+1)))

def ofRows : Bare F u r X η θ B where
  run a j := (P a j).run
  one := hB
  room := h
  test a j := (P a j).test
  cost a _ _ j := (P a j).bound

theorem located_ofRows : (ofRows h hB P).Located := by
  intro a j w f hf
  apply (P a j).located (chart w) w.property.1 w.property.2 f
  intro x hx hc
  apply hf
  rw [track,ite_eq_left hx]
  exact ⟨Finset.insert_subset hx w.property.1,hc⟩

end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Insert.Refine.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Gate

/-! The signed observation must cover both the size of the
padded diagram and the logarithmic extent of its locations.
The conditions concern the original source before any opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Estimate

open Network Network.Flow
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ}

def volume (F : Frame κ) (v : Flow.Family) := expense F.ratio.val v.2

def region (F : Frame κ) (p : Hulled) := volume F (Flow.pad p.1 p.2)

structure Inside (N : Tuning κ) (t₀ : F.Tone) (z : Point 2) (a : ℤ)
    (A : ℝ) (p : Hulled) (l : ℕ) (δ : ℝ) : Prop where
  entry : Room.Entry F.protect F.ratio.val p.2 (F.finer N.finer) p.1
  sound : Room.SoundAt F N F.bound p
  clock : |(a:ℝ)| ≤ A
  length : (l:ℝ) ≤ A
  size : region F p ≤ A
  extent : Time.extent F p ≤ A
  center : radius (z + F.period^a • p.2.1 - Limb.origin t₀) ≤ Real.exp A
  width : δ ≤ F.period^a * p.2.2.val

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Estimate
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Transport.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Both

/-! A single allowance for the positions, signed times and measured scope of an exterior cap, including every short template preceding the cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Transport

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Network Critical
open WordJet (Direction)
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Network.Flow.Mark (Space Book Leg placeLeg affine)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {g : Sphere}
    {c : Option (Fin F.ends.count)} {j : ℕ} {z : Point 2}

open Network.Flow (Fit pad expense)
open Network.Flow.Room (Ample Margins capSize)
open Graph.Exterior.Charge (scene hull region index)
open Real (exp log)
open Graph.Exterior.Measured
open Flow.Mark.Book (sphere)
open Flow.Joint.Density.Annulus (remote)

variable {t : ℤ} {A B W : ℝ} {m : ℕ}

def pattern (F : Frame κ) (l : ℕ) (i : Fin F.ends.count) :=
  (F.ends.inner i).at F.ends.unit (sphere F.ratio Frame.unit l)

structure Bounds (F : Frame κ) (N : Tuning κ) (c : Option (Fin F.ends.count))
    (j : ℕ) (z : Point 2) (t : ℤ) (A : ℝ) : Prop where
  time : |(t:ℝ)| ≤ A
  length : (index c j:ℝ) ≤ A
  extent : Time.extent F (hull F N c j z) ≤ A
  size : expense F.ratio.val
    (pad (scene F c Frame.unit j) (hull F N c j z).2).2 ≤ A
  angle : |(F.octave (hull F N c j z).2.2.val:ℝ)| ≤ A
  phase : |((t+F.octave (hull F N c j z).2.2.val:ℤ):ℝ)| ≤ A
  position : radius (F.period^t • z) ≤ exp A
  domain : F.period^t • z ∈ remote F N (Flow.vacant,(0,F.tone t)) (index c j)
  small : 16*(hull F N c j z).2.2.val ≤ radius z
  separated : 16*F.period^(t+F.octave (hull F N c j z).2.2.val) ≤ radius (F.period^t • z-0)
  primary : ∀ (t₀ : F.Tone) (x : Point 2), radius (x-Limb.origin t₀) ≤ exp A →
    Control.Placed t₀ x t (scene F c Frame.unit j) (Control.allowance F * A)
  label : ∀ t₀ : F.Tone, Control.Placed t₀ (Limb.origin t₀) t (scene F c Frame.unit j) A
  labels : ∀ t₀ : F.Tone, ∀ l < index c j, ∀ i : Fin F.ends.count,
    Control.Placed t₀ (Limb.origin t₀) t (pattern F l i) A

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Transport
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Homogeneous

/-! Compare diagrams by their unordered nodes, using every normal observation. At the moved support the color signs multiply before the sums over labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

def Same (η : Wide) (x y : Mass F u) : Prop :=
  ∀ L : Mass F u →L[ℝ] ℝ, Tested L →
    (∀ a b : Local F u, nodes a.val = nodes b.val → L (Slot.point η a) = L (Slot.point η b)) →
      L x = L y

def Paired (η : Wide) (g : Group3) (x : Support.Space F u r X) (y : Support.Space F u r Y) : Prop :=
  ∀ (L : Support.Space F u r X →L[ℝ] ℝ) (R : Support.Space F u r Y →L[ℝ] ℝ),
    Tested L → Tested R →
    (∀ (a : Support.Fiber F u r X) (b : Support.Fiber F u r Y),
      (nodes a.val).image (Cube.item g) = nodes b.val →
        L (Support.point η a) = polarity g.2 a.val * R (Support.point η b)) →
      L x = R y

def Agrees (η : Wide) (x y : Support.Space F u r X) : Prop :=
  ∀ L : Support.Space F u r X →L[ℝ] ℝ, Tested L →
    (∀ a b : Support.Fiber F u r X, nodes a.val = nodes b.val →
      L (Support.point η a) = L (Support.point η b)) → L x = L y

def Balanced (η : Wide) (A : ℝ) (x : Bundle.Activity F u r) : Prop :=
  ∀ (g : Group3) (X Y : Finset Site), X.image (site g.1) = Y →
    Paired η g (Bundle.view F u r A X x) (Bundle.view F u r A Y x)

def Fixed (η : Wide) (x : Mass F u) : Prop :=
  ∀ g : Group3, Same η (Cube.push g x) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end

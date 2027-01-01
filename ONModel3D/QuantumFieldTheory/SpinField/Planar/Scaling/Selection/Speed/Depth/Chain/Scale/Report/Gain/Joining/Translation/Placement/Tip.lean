module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Propagation

/-! At opposite ends of two corresponding private subtrees, all child digits and the terminal letter use the same frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)


open Finset
variable {Φ : Point 2 → Point 2} {w : Point 2 → ℝ} {g : Index → SpinTest 2}

open Recovery.Letter.Restart.Symmetry (Group3 point point_linear spin site)
open Meet.Restart.Tagged.Omit (transform spatial internal)
variable {G C : Group3} {Ψ : Point 2 → Point 2} {v : Point 2 → ℝ}
    {q : Index → SpinTest 2} {x : Point 2}

open Recovery.Layer.Band.Tree (child child_mem offset)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (embed_site)
open Recovery.Letter.Restart (wide)
variable {m n k : ℕ} {y z : Site}

open Experiment.Reading (tip)
local notation "actDigit" => Recovery.Letter.Restart.Symmetry.digit

theorem Align.tip_pair (h : Align C m n z y) (k : ℕ) (p : Fin k → ↥(box m)) :
    Align C m (n+k) (tip m k z (actDigit C.1 m ∘ p)) (tip m k y p) := by
  induction k generalizing z y n with
  | zero => exact h
  | succ k ih =>
    rw [show n+(k+1) = n+1+k by omega,tip,tip]
    exact ih (h.child_pair (p 0)) (Fin.tail p)

theorem align_tip (C : Group3) (m k : ℕ) (z y : Site) (d : ↥(box m))
    (p : Fin k → ↥(box m)) (e : ↥(box m)) :
    Align C m (k+2)
      (child m (tip m k (child m z (actDigit C.1 m d)) (actDigit C.1 m ∘ p)) (actDigit C.1 m e))
      (child m (tip m k (child m y d) p) e) := by
  have h : Align C m 0 z y := fun _ => rfl
  rw [show k+2 = 0+1+k+1 by omega]
  exact ((h.child_pair d).tip_pair k p).child_pair e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end

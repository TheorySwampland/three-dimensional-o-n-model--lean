module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Item
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Exterior

/-! The two actual contact columns tested on points and on complete low templates of the original physical frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Network.Flow.Room (tag socket)
open Acceleration.Start
open Contact (End move sign coefficient)
open Mark.Tree (nodes_join)
open Recovery.Letter.Restart.Symmetry (site)
variable {G : Frame κ} {T : Tuning κ} {o : F.Tables} {ℓ : ℕ}
    {g : Group3} {x : Item} {i j : Contact.End G}
set_option maxHeartbeats 1200000
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {M : Motor F T ℓ o} {W : Flow.Family → ℝ} {E : G.ends = F.ends}

structure Near (M : Motor F T ℓ o) (W : Flow.Family → ℝ) : Prop where
  leg : ∀ (g : Group3) (a b : Fin 2) (j : Fin ℓ),
    M.near.form W (.inr a,b,j) = g.2.sign b * g.2.sign a *
      M.near.form W (.inr (g.2.perm a),g.2.perm b,j)
  tip : ∀ (g : Group3) (b : Fin 2) (j : Fin ℓ) (f : Finset Item → ℝ),
    (∑ i : Fin F.ends.count, (Contact.dual M).form W (i,b,j) *
        (polarity g.2 (F.lowWord i) * f ((nodes (F.lowWord i)).image (Cube.item g)))) =
      g.2.sign b * ∑ i : Fin F.ends.count, (Contact.dual M).form W
        (i,g.2.perm b,j) * f (nodes (F.lowWord i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end

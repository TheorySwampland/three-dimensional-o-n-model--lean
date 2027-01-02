module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Near

/-! The original template column law passes to the repriced frame by its actual equality of endpoint systems. -/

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

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem cast_low (he : G.ends = F.ends) (i : Fin G.ends.count) :
    G.lowWord i = F.lowWord (Fin.cast (congrArg Ends.count he) i) := by
  cases G
  cases F
  dsimp only at he
  subst_vars
  rfl

theorem Near.repriced (h : Near M W) (he : G.ends = F.ends)
    (g : Group3) (b : Fin 2) (j : Fin ℓ) (f : Finset Item → ℝ) :
    (∑ i : Fin G.ends.count, (Contact.dual M).form W
        (Fin.cast (congrArg Ends.count he) i,b,j) *
        (polarity g.2 (G.lowWord i) * f ((nodes (G.lowWord i)).image (Cube.item g)))) =
      g.2.sign b * ∑ i : Fin G.ends.count, (Contact.dual M).form W
        (Fin.cast (congrArg Ends.count he) i,g.2.perm b,j) * f (nodes (G.lowWord i)) := by
  let q := finCongr (congrArg Ends.count he)
  have ht := h.tip g b j f
  rw [← Equiv.sum_comp q,← Equiv.sum_comp q (fun i => (Contact.dual M).form W
    (i,g.2.perm b,j) * f (nodes (F.lowWord i)))] at ht
  simp only [cast_low he]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end

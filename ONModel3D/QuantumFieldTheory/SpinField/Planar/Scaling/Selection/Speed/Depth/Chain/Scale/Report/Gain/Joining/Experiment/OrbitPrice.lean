module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ColorTurn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Separation

/-! Invariance of a selected spherical column implies exact price invariance on every microscopic word, including words outside the support of any test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open QFTInfra.Foundation (Point)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 Space Signed site site_box point point_linear digit bits)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Menu (node rounded picked)
open Selection.Network.Flow.Slot (scale)
open scoped Classical

namespace Price

variable {κ : Type} {F : Frame κ} {m j : ℕ} {r s : ℝ} {x : Point 2}

open Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open Acceleration.Menu (Signal fold)
open Selection.Letter.Packet.Field.Annulus.Symmetry (factor)
open Carrier.Spin (carryWord)

variable {A : Type} [Fintype A] {u Δ σ : ℝ} {n b k : ℕ}
    (q : Signal A F u Δ σ) {β : Group3 →* Equiv.Perm A}

variable [Fintype κ] {q}

def Fixed (F : Frame κ) (a : κ → ℝ) :=
  ∀ g : Group3, Mark.Group.action ℝ g (Mark.fill (Mark.column F ℝ) a) =
    Mark.fill (Mark.column F ℝ) a

theorem turn_column (ht : Natural q β) (g : Group3) (hr : ClearAt F r)
    (w : Word A m) (a : κ → ℝ) :
    read q r m j n b k w (Mark.Group.action ℝ g (Mark.fill (Mark.column F ℝ) a)) =
      read q r m j n b k ((carryWord β g m).symm w) (Mark.fill (Mark.column F ℝ) a) := by
  simp only [Mark.fill_apply,Mark.column,Frame.lowWord,map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (Finset.sum_congr rfl fun z _ =>
    congrArg (_ • ·) (turn_read ht g (F.ends.inner z) (hr m j z) w))

theorem rotated (ht : Natural q β) (g : Group3) (hr : ClearAt F r)
    {a : κ → ℝ} (ha : Fixed F a) (w : Word A m) :
    fold F (fun z => q.weight r m j n b k (F.ends.inner z) (carryWord β g m w)) a =
      fold F (fun z => q.weight r m j n b k (F.ends.inner z) w) a := by
  rw [← fold_at,← fold_at,← ha g,turn_column ht g hr,Equiv.symm_apply_apply]
  rw [ha]

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end

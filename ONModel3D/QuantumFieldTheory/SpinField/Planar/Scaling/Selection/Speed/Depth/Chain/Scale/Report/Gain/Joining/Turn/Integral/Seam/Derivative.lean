module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Link

/-! The measured link is the derivative of the dual up to its sign. Each pairing uses the full response in the template hull. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Finset Network Network.Flow
open Recovery.Letter.Restart.Symmetry (Group3)
open Acceleration.Start.Transfer (Pair)
open Rigid (pairNodes pairSign transformed)
open Calibration.Parent.Seed.Kernel (PairInvariant)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {T : Tuning κ} {o : F.Tables} {d : ℕ}
    (M : Motor F T d o) (W : Flow.Family → ℝ)

def facing (j : Fin d) (a : Pair F) :=
  M.answer.form W (Motor.facing F T a,j)

theorem derivative (ha : Room.Ample F T F.bound) (j : Fin d) (a : Pair F) :
    M.linkRow.form W (a,j) = ∑ b : Pair F,
      M.link'.form W (b.1,a.2) * M.link'.form W (a.1,b.2) * facing M W j b := by
  change (∑ b : Pair F, M.link'.form W (b.1,a.2) * M.link'.form W (a.1,b.2) *
    M.pairingRow.form W (b,j)) = _
  refine sum_congr rfl fun b _ => congrArg
    (M.link'.form W (b.1,a.2) * M.link'.form W (a.1,b.2) * ·) ?_
  rw [Motor.pairingRow,Joint.Density.paid]
  · exact one_mul _
  exact ha.facing_price M b j

theorem derivative_fixed (ha : Room.Ample F T F.bound) (hf : Fit F)
    (hD : PairInvariant F (M.link'.form W)) (j : Fin d)
    (hb : ∀ a b, pairNodes F a = pairNodes F b → facing M W j a = facing M W j b)
    (ht : ∀ (g : Group3) a b, transformed g (pairNodes F a) = pairNodes F b →
      facing M W j a = pairSign F g a * facing M W j b) :
    PairInvariant F (fun a => M.linkRow.form W (a,j)) := by
  intro g V
  simp only [derivative M W ha]
  exact contract hf (hD g) (facing M W j) hb (ht g) V

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end

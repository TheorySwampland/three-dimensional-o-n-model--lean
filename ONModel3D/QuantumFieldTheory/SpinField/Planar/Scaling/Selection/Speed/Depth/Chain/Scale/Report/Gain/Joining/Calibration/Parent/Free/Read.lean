module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Direct

/-! Use all the original empty-packet records and the actual word
lookup to evaluate an unoccupied parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free

open Finset Network Network.Flow Acceleration Function
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (zone)
open Slot (Mass Room)
open Cluster (Scheme)
open Recovery.Letter (Word)
open Symmetry.Cube (probe delayed)
open Precision.Raise (word child_free child_cover Record)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ t γ : ℝ} {m n : ℕ} {η : Wide}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (z : Site) (S : Finset (Grid m)) (h : Room F u η γ) (o : F.Tables)
    (b : Gap.Physical.Block F m u t) (d : Entries A F (r*(1/2+δ)) r)
    (U : A → Mass F u) (pad : A) (f : Word A m → ℝ)

def emptyPacket (η : Wide) :=
  ∑ x : Record A (packet H) (grid z S),
    f (word (packet H) pad x z) •
      Precision.Raise.raw g η (packet H) l.edge (child_free S {z} ∅) l.small l.lattice
        (output m z) (child_cover S {z} ∅) d U x

theorem read {O : Family} (hO : Symmetry.Cube.Cover F u O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width)) :
    view h o g.room z O r (emptyPacket g l z (zone m t) d U pad f η) =
      ∑ w, Gap.Array.extend (zone m t) pad
        (Gap.Array.row (b.test η h.fit.one (probe h o (delayed F (l.index+1) O))) (fun _ => U)) w *
          f w := by
  rw [emptyPacket,← Equiv.sum_comp (records (A := A) H z (zone m t)),map_sum,Gap.Array.sum_extend]
  refine sum_congr rfl fun w _ => ?_
  rw [read_word,raw_record,map_smul,smul_eq_mul,mul_comm]
  exact congrArg (· * _) (direct g l z h o b hO hi (U ∘ w)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free
end

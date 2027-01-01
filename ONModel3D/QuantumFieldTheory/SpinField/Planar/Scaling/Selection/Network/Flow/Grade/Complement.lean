module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Sample

/-! The finite subtraction preceding the first local observation has uniformly bounded matrix entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Cut (Label label blank Combination)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open Mark (word view)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
  (Hall point labels point_pair Data unit_inv)
open Stress.Insertion.Radial (energy flow_vector vector_eq_state)
open Letter.Period.Magnetic.Short (lens)
open scoped Classical RealInnerProductSpace

variable {κ : Type} {F : Frame κ} {K : Kernel 2} {Q : FieldLaw 2} {δ : ℝ}

open Mark (Book gram panel moment)
open Slot (Room Placement ValidLocal)
open Mark.Book (Remote)

variable [Fintype κ] {o : F.Tables} {t : Gain F o} {b : Book κ}
    {η : Wide} {u γ C A Δ : ℝ} {w O : Family}

namespace Sample

local notation "S" => Sample t b η C A Δ

theorem signal (h : Room F u η γ) (place : Placement F u) (hw : ValidLocal F u w)
    (hp : Plain w) (i : κ) :
    Limited fun p : S => Mark.top F p.L (word ℝ w) i := by
  change Limited fun p : S => Mark.row F p.L i (word ℝ w)
  simp only [Mark.row_apply]
  refine Limited.sum fun j => Limited.mul (Limited.const _) ?_
  exact unmarked h hw hp (Book.top_remote h.fit place j) (F.topWord_plain _ _)

theorem coefficient (h : Room F u η γ) (place : Placement F u) (hw : ValidLocal F u w)
    (hp : Plain w) (i : κ) :
    Limited fun p : S => p.D (Mark.top F p.L (word ℝ w)) i := by
  simp only [Book.apply_entry]
  refine Limited.sum fun j => Limited.mul ?_ (signal h place hw hp j)
  exact ⟨|A|,abs_nonneg _,fun p => (p.bound i j).trans (le_abs_self _)⟩

theorem column (h : Room F u η γ) (he : F.ends = b.ends) (hC : 0 ≤ C)
    (place : Placement F u) (hO : Remote F O) (hq : Plain O) (j : κ) :
    Decays t.rate fun (p : S) n => reading O p n (Mark.column F ℝ j) := by
  simp only [Mark.column,map_sum,map_smul,smul_eq_mul]
  refine Decays.sum fun i => Decays.mul (Limited.const _) ?_
  exact marked h he hC (place.localWord i) (F.lowWord_plain i) hO hq

theorem complement (h : Room F u η γ) (he : F.ends = b.ends) (hC : 0 ≤ C)
    (place : Placement F u) (hw : ValidLocal F u w) (hp : Plain w)
    (hO : Remote F O) (hq : Plain O) :
    Decays t.rate fun (p : S) n => reading O p n (p.chain.rest (word ℝ w)) := by
  change Decays t.rate fun (p : S) n => reading O p n
    (word ℝ w - Mark.fill (Mark.column F ℝ) (p.D (Mark.top F p.L (word ℝ w))))
  simp only [Mark.fill_apply,map_sub,map_sum,map_smul,smul_eq_mul]
  refine Decays.sub (marked h he hC hw hp hO hq) ?_
  exact Decays.sum fun i => Decays.mul (coefficient h place hw hp i) (column h he hC place hO hq i)

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end

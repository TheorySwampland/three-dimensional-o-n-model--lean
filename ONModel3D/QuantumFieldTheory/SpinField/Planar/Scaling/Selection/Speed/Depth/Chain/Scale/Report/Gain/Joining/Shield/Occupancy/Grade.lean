module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.SingleGrade

/-! For a fixed truncation assign each invalid record a grade beyond every coefficient that can occur. The underlying kernels remain unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Seed (Bare Mark valid)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Local (site region)
open Acceleration.Start.Transfer
open Translation.Reversal.Monomial (unassigned)
open scoped Classical NNReal

variable {κ Z : Type} {F : Frame κ} {T : Tuning κ}
    {V Y X : Finset Site} {S R : Finset ↥V} {i : ↥V}
    {B C K u r b t : ℝ} {η θ a : Wide} {s : ℝ≥0}
    {D : Bare F u r X η θ B} {D' : Bare F u r X η θ C}

set_option maxHeartbeats 900000

open Shield.Zoom (Columns)
open Activation.Record (singleRow)
variable [Fintype Z] (P : Kernels ↥V Z F u r X η θ B C K)
    (h : Keeps P) (ha : η.val < a.val) (hb : a.val < θ.val)

def penalty (n : ℕ) (w : State ↥V Z F u r X) : ℕ := if Sound w then 0 else n+1

def guarded (n : ℕ) : Record F (State ↥V Z F u r X) η θ (B+K) X :=
  { record P with
    used := penalty n
    support := by
      intro a j w f hf
      by_cases hw : Sound w
      · exact h a j w hw f fun y hy => hf y (by rw [penalty,ite_eq_left hy]; exact Nat.zero_le _)
      have hf' : f = 0 := by
        refine Table.ext fun y => hf y ?_
        rw [penalty,penalty,ite_eq_right hw]
        split <;> omega
      rw [hf',map_zero] }

variable {A : Type} (c : Columns A F u r θ)
    (z : Z) (x : ↥Y → A)

omit [Fintype Z] in
theorem source (hy : Y ⊆ X) (hd : Disjoint Y V) (n i : ℕ) :
    singleRow c ↥V z X Y x i ∈ grade (penalty n) (0+i) := by
  rw [singleRow]
  split
  · intro f hf
    rw [c.evaluate ↥V z hy]
    have he : N.pre (Columns.marked ↥V z hy) (Columns.measured ↥V z hy) f = 0 := by
      refine Table.ext fun w => ?_
      rw [N.pre_apply]
      apply hf
      have hs : Sound (Columns.marked ↥V z hy w) := by
        refine ⟨⟨hy,w.property⟩,fun k => ?_⟩
        exact iff_of_false (fun hk => disjoint_left.mp hd hk k.property) (notMem_empty _)
      rw [penalty,ite_eq_left hs]
      exact Nat.zero_le _
    rw [he,map_zero]
  exact (grade _ _).zero_mem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end

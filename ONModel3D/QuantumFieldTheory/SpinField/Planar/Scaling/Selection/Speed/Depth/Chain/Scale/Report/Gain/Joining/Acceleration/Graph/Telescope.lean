module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Pair

/-! The renewal sum restores the subtracted columns.
The identity holds in the polynomial algebra before taking
any expectation, so it can still be translated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph

open Network Network.Flow
open Network.Flow.Mark
open Network.Flow.Slot (ValidLocal)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open QFTInfra.Foundation (Point radius)
open Mobius.Table (Kit tree run kids_eq zoom stretch)
open Diagram.Forest (subtree children child_subtree_card_lt)
open Finset
open scoped Classical

variable {κ : Type} [Fintype κ] {K : Kernel 2} {Δ A B u : ℝ} {k : Kit κ}
    {F : Frame κ} {w : Flow.Family}

open Network.Flow.Slot (Room Local Mass Placement armLabel)
open Calibration
open Letter.Period.Magnetic.Placement (translate marks_shift)
variable {a γ : ℝ} {η : Wide} {S : Local F u → Prop} {x : Mass F u} {X : Mobius.Table}
    {h : Room F u η γ} {p : Placement F u}


open Stress (magneticExtension)
open Stress.Insertion.Radial (Space UnitRadius)
open Joint.Change (exterior)
open Mobius.Table (act state)
open Network.Flow.Slot (Block)

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {m : High.Panel h p (Space (magneticExtension K) Δ) U}

namespace Model

variable (v : Model m k)
include v

theorem cutter_eq (X : Mobius.Table) :
    cutter K Δ k X = X - insert k (m.D (listing K Δ k X)) := by
  change Mobius.Table.cut K Δ k.entry k.inner k.outer X =
    X - ∑ i, m.D (listing K Δ k X) i • k.inner i
  rw [Mobius.Table.cut]
  refine congrArg (X - ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [apply_eq_sum,Mobius.Table.coef]
  simp only [v.linear.dual]
  rfl

theorem telescope (n : ℕ) (T : Mobius.Table) :
    (unitStep F Δ ^ (n+1)) T = program K Δ k F n T +
      ∑ j ∈ range n, program K Δ k F j
        (insert k (m.D (listing K Δ k ((unitStep F Δ ^ (n-j)) T)))) := by
  let S := unitStep F Δ
  let M := S.comp (cutter K Δ k)
  have hstep (n : ℕ) (Y : Mobius.Table) : program K Δ k F (n+1) Y = M (program K Δ k F n Y) :=
    program_succ _ _
  have hzero (Y : Mobius.Table) : program K Δ k F 0 Y = S Y := by rw [program,pow_zero]; rfl
  induction n with
  | zero => rw [zero_add,pow_one,sum_range_zero,add_zero,hzero]
  | succ n ih =>
    rw [sum_range_succ',Nat.sub_zero,← add_assoc]
    simp only [Nat.add_sub_add_right,hstep,← map_sum,← map_add,← ih,hzero]
    let Y := (unitStep F Δ ^ (n+1)) T
    rw [pow_succ' (unitStep F Δ) (n+1),mul_apply_eq_comp]
    change S Y = S (cutter K Δ k Y) + S (insert k (m.D (listing K Δ k Y)))
    rw [v.cutter_eq,← map_add,sub_add_cancel]

end Model
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph
end

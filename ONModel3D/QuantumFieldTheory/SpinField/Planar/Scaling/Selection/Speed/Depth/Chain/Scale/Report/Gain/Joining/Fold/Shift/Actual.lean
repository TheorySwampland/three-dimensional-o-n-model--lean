module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Settle

/-! Choose one tilted small sheet before specifying the displacement or the real test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Actual.Update (Layers)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A}
    {s k r n N M : ℕ} {v : Site} {d D c B δ : ℝ} {H : ℕ → Layers A}

open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop atSite Sees chart localChart table_crop add_inside neg_inside)
open Chain.Scale.Report.Gain (ReadsOn)
open StatisticalMechanics (mem_move)
open Critical.Cut (box_subset)
open Real (exp)

local notation "τ" => StatisticalMechanics.move


open Energy (Budget near ceiling premium reserve)
open Word.Survey (Sheet innerSheet)
local notation "P₀" => table

variable {hq : ∀ S y, 0 < entries q S y}
    {f : Word A (2*N) → ℝ} {h : τ v (box (4*N)) ⊆ box M}

variable {U : Reference.Expansion ℕ A X} {x : X} {L Z ε : ℝ}

theorem actual (hb : Budget q H k r d D) (hs : Screen q hq c B)
    (hc : 0 < c) (hB : 0 ≤ B) (hn : 32 ≤ N) (hm : 32*N ≤ M)
    (hr : 0 < r) (hU : Lattice.Compatible U)
    (hl : BoundedJet (table q hq (box M)) k 2 L (relative q U s x (box M)))
    (hC : Centered q hq U s k x M H r δ)
    (ht : ceiling k M D ≤ Z) (hi : premium k M D ≤ Z)
    (he : amount k N M d D c B L δ ≤ ε) :
    let p := table q hq (box (4*N))
    ∃ W : Sheet N A → Direction, (∀ y, constantCoeff (W y) = 1) ∧
      BoundedJet p k 16 Z W ∧
      BoundedJet p k 8 Z (fun y => (project univ p.mass (Lattice.curtain N) W y)⁻¹) ∧
      ∀ e : Site, ‖e‖ ≤ 1 → Settles q hq U s k x e N W ε := by
  have hm' : 4*N ≤ M := by omega
  refine ⟨Marginal.weight H (4*N),Marginal.weight_one H (4*N),?_,?_,?_⟩
  · exact (hb.weight hq (by decide) ((show 16 ≤ reserve r by unfold reserve; omega).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) hm').mono ht
  · exact (hb.inverse hq (by decide) (by unfold reserve; omega) hm' (Lattice.curtain N)).mono hi
  intro e hv f hf
  exact (settle hb hs hc hB hn hm hv hr hU hl hC hf).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end

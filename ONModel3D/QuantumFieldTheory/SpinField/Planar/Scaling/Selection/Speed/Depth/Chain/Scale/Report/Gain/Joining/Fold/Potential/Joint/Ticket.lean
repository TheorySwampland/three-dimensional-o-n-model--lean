module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Physical

/-! Read each clipped coefficient with the original exterior estimate on the half panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)


open Reference
open Meet.Taylor (table)
open Meet.Terminal (support)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine le_combine)
open Update.Ring (combine_mono)
open Recovery.Letter (Word)
open Reverse (Test lift)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior (channel tableAt background crop)
open Marginal (weight_one)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n M N j k t r a s : ℕ} {K : Channel (width m) A}
    {p q : Letters A} (hc : Meet.Mixing.Interior K)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    {E B D C : ℝ} {y : ℕ → Update.Power.Pair A s} {H : ℕ → Update.Layers A}
    {U : Word A (combine N m) → Direction} {T : Word A N → Direction}

local notation "μ" => tableAt (m := m) hp N
local notation "ν" => table q hq (box N)
local notation "W" => background y m N
local notation "K₀" => channel hc N

set_option maxHeartbeats 1700000

variable {F : ℕ → Reverse.Row A s} {δ : ℝ}

omit [Nonempty A] in
theorem ticket (hN : N ≤ s) {hM : M ≤ N} (hm : M ≤ N/2)
    (ht : 0 < t) (hD : 1 ≤ ((k:ℝ)+1)*D)
    (hT : ∀ d ≤ k, Coordinate.Center.Ticket q hq N
      (fun u => Advance.weighted (Update.average hq s) F (crop hN u)) H d t δ)
    (he : 2*(((k:ℝ)+1)*D)*δ ≤ E) :
    ∀ d ≤ k, ∀ f, BoundedJet (table q hq (box M)) k t (((k:ℝ)+1)*D) f →
      |coeff d (reading ν (rows hq F hN) (centeredTest ν (Shift.outer N)
        (Marginal.weight H N) (crop hM f)))| ≤ E := by
  intro d hd f hf
  have ha := Advance.crop_bound hq ht hm hf
  have hb := Advance.weaken ha (zero_lt_one.trans_le hD) hd ht le_rfl
  rw [rows_read]
  exact (hT d hd _ (by linarith only [hD]) _ hb).trans he


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Local.Box
import Mathlib.Tactic.Positivity

/-! Use the process and its actual limiting law at the enlarged slope required by both rows of the passage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Reference Carrier
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
open Carrier.Balance (Book)
open Joining.Projection (Bounds)
open Joining.Transport (Near)
open scoped Classical

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m M : ℕ} {a : Bounds} {r : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {q : Letters A} {hq : Trace.Strict q}
    {x : Process β a t s} {B d c P Q : ℝ}

theorem Extent.local_supply (u : Extent m a B d c) (hB : 1 < B) (hP : 0 < P) (hQ : 0 ≤ Q)
    (h : Precision.LocalAt x.strict hq B M P) (hr : Precision.RowsAt x B M Q) :
    Supply u x hq M (Precision.LocalAt.cost B M P ((u.W+1)*width m + m) + Q) := by
  have hb := h.at_slope hB ((u.W+1)*width m + m)
  have hC := Precision.LocalAt.cost_pos hP B ((u.W+1)*width m + m) M
  refine ⟨fun i => Precision.BoxesAt.tables hb hr hB u.Wnn hC.le hQ i _ le_rfl,?_⟩
  intro i n hn
  exact Near.mono (hb i n (u.extend le_rfl hn))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hQ)
      (Joining.Transport.rate_pos (zero_lt_one.trans hB) M i).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end

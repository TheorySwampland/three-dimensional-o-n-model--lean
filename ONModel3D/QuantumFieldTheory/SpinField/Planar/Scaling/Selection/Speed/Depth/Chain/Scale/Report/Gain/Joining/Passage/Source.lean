module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Tables
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Inspection

/-! Compare actual and stationary source readings at the radius used
for the transition itself. Both bounds use the same tolerance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open History (Stage Matches predicted)
open Carrier.Contact (Words Follows)
open Carrier.Balance (Book Track NormLE)
open Joining.Projection (Certified Bounds forcing)
open Real (exp)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j k M C₀ L₀ k₀ : ℕ} {a : Bounds} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {r : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {q : Letters A} {W : Hilbert q} {d D c C K₀ c₀ : ℝ}

open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (average Symmetric)

variable {β : Group3 →* Equiv.Perm A}

open Carrier.Balance (blockTable block_image Moment tape)
open Meet.Taylor (table)
open Joining.Transport (Near reading)
open Joining.Projection (historyLaw tape_near retarget_distance forcing_distance)
open Recovery.Layer.Band.Tree (combine)

variable {x : Process β a t s} {i n : ℕ} {hq : Trace.Strict q} {δ ε : ℝ}

theorem Tables.comparison (h : Tables x hq i n δ)
    (hr : r.kernel = rule hc 0) (hs : Certified a hq hq (rule hc 0) J b s)
    (hk : 2 ≤ k) (he : 0 ≤ ε) (hd : δ + (box n).card * δ ≤ ε^k) :
    Near (tape (blockTable (x.law i) (x.strict i) m n) (rule (x.interior i) 0))
      (tape (blockTable q hq m n) (rule hc 0)) (ε^k) ∧
    Moment (table (x.law (i+1)) (x.strict (i+1)) (box n)) k
      (24*(a.sensitivity A U m s.length+4*a.height A U m s.length)*ε +
        12*a.amount A U m s.length k*exp (-(a.decay k*n)))
      (fun y => reading (x.strict (i+1)) n (x.input i) y - reading hq n (forcing hq hq J b s a.j) y) := by
  refine ⟨Near.mono (h.terminal_tables hr) hd,forcing_distance (x.fit i) hs hk he (Near.mono h.records hd)
    (fun w => (h.private_rows w).trans (le_trans ?_ hd))⟩
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end

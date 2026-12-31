module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Process
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Distance
import Mathlib.Tactic.Positivity

/-! A common finite-word comparison for two readings of the trial.
The comparison of private rows reduces exactly to the output rows. -/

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

structure Tables (x : Process β a t s) (hq : Trace.Strict q) (i n : ℕ) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  fine : Near (table (x.law i) (x.strict i) (box (combine n m)))
    (table q hq (box (combine n m))) δ
  rows : ∀ w, ∑ y, |(rule (x.interior i) 0 w).mass y - (r.kernel w).mass y| ≤ δ

namespace Tables

variable (h : Tables x hq i n δ)
include h

theorem private_rows (w : Word A m) :
    ∑ u, |(History.retarget t (rule (x.interior i) 0) w).mass u - (J w).mass u| ≤ δ :=
  (retarget_distance t _ w).trans_le (h.rows w)

theorem records :
    Near (historyLaw (x.strict i) (History.retarget t (rule (x.interior i) 0)) n)
      (historyLaw hq J n) (δ + (box n).card * δ) :=
  tape_near (Near.image h.fine (block_image _ (x.strict i) m n) (block_image q hq m n))
    h.private_rows

theorem terminal_tables (hr : r.kernel = rule hc 0) :
    Near (tape (blockTable (x.law i) (x.strict i) m n) (rule (x.interior i) 0))
      (tape (blockTable q hq m n) (rule hc 0)) (δ + (box n).card * δ) := by
  rw [← hr]
  exact tape_near (Near.image h.fine (block_image _ (x.strict i) m n) (block_image q hq m n)) h.rows

end Tables

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end

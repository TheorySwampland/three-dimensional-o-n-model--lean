module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Extent
import Mathlib.Tactic.Positivity

/-! Enlarge the slope once, then pay the one lost power of the
geometric rate for all fine tables and moving output rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
open Carrier.Balance (Book)
open Carrier.Tier (Slim Respects)
open Joining.Projection (Certified Bounds forcing)
open Joining.Transport (rate target allowance)
open Real (log)
open scoped Classical Topology

open Meet.Taylor (table)
open Joining.Transport (Near)

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m M n L₀ : ℕ} {a₀ a : Bounds} {K : Channel (width m) A}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {q : Letters A}
    {x : Process β a t s} {B d c P Q : ℝ}

structure Supply (u : Extent m a B d c) (x : Process β a t s) (hq : Trace.Strict q)
    (M : ℕ) (H : ℝ) : Prop where
  coarse : ∀ i, Tables x hq i (Joining.Transport.radius u.W i) (H*rate B M i)
  near : ∀ i n, n ≤ Joining.Transport.radius u.W i →
    Near (table (x.law i) (x.strict i) (box n)) (table q hq (box n)) (H*rate B M i)

variable {hq : Trace.Strict q} {u : Extent m a B d c} {H : ℝ}

theorem Supply.inner (h : Supply u x hq M H) (i : ℕ) :
    Near (table (x.law i) (x.strict i) (box (Joining.Transport.radius u.D i)))
      (table q hq (box (Joining.Transport.radius u.D i))) (H*rate B M i) :=
  h.near i _ (Nat.ceil_mono (mul_le_mul_of_nonneg_right u.DW (by positivity)))

theorem Extent.supply (u : Extent m a B d c) (hB : 1 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : Precision.VolumeAt x.strict hq B (M+1) P) (hr : Precision.RowsAt x B M Q) :
    Supply u x hq M (P*u.T+Q) := by
  have hb := Precision.Boxes.at h hP hB u.card
  have hT := u.Tpos
  refine ⟨fun i => Precision.BoxesAt.tables hb hr hB u.Wnn (by positivity) hQ i _ le_rfl,?_⟩
  intro i n hn
  exact Near.mono (hb i n (u.extend le_rfl hn))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hQ)
      (Joining.Transport.rate_pos (zero_lt_one.trans hB) M i).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end

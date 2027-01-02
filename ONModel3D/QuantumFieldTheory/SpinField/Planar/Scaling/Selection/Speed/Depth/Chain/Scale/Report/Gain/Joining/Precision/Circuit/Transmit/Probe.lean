module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.View

/-! Pair each split of the child coordinates with the actual signed coefficient at its fixed parent word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit

open Finset Acceleration Turn
open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root
open Register (Geometry Packet)
open Translation.Packet (packets mem_packets)
open Board (available vacant)
open Roster (Words Ledger pull retained far)
open Regroup (options mem_options Far together)
open Draw (Marked Choice output)
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {B U A Z M X Y : Finset Site}
    {T D : Finset (Finset Site)} {p : Marked} {J : Finset (Grid m)}

set_option maxHeartbeats 900000
variable (s : Scope m U A B Z M)
    (hp : p.1 ∈ packets H (available H U B))
    (ht : T ∈ packets H (available H A (target m M p)))
    (c : Choice m H (labels H U) T)
    (v : ↥(options m (A \ M) p)) (w : Far m (A \ M) c)

local notation "M₀" => target m M p
local notation "R₀" => retained J Z p v
local notation "C₀" => vacant A (target m M p) T
local notation "D₀" => together p c v w
local notation "I₀" => Roster.line J Z p c v w
local notation "E₀" => labels H U
open Network Network.Flow Calibration
open Letter.Period.Magnetic
open Slot (Mass Room)
open Support (Space)
open Parent (Length Entries)
open Initial.Place (Invariant)
open Report (zone)
open Exterior (Reading Separation)
open Board (focus)
open Regroup (discarded)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable {κ F₀ : Type} {F : Frame κ} {n : ℕ} {γ t : ℝ} {η : Wide}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (h : Room F u η γ) {o : F.Tables}
    (b : Gap.Physical.Block F m u t)

local notation "v₀" => r*(1/2+δ)
variable {C : Type} [Fintype C]
    (old : Words C B → Space F (r*(1/2+δ)) r B)
    (d : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    (pad : C) (x : Words C U)
    (hj : Roster.Core H (zone m t))
    (ha : p ∈ Draw.attached m H (labels H U) M)
    {Q : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ}
    {Q' : Space F (r*(1/2+δ)) r A →L[ℝ] ℝ}
    (hQ : Reading η o Placement.empty Q) (hQ' : Reading η o Placement.empty Q')
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

local notation "J₀" => zone m t
local notation "X₀" => retained (zone m t) Z p v
local notation "S₀" => Roster.rest U (Roster.line (zone m t) Z p c v w)
local notation "e" => (Packet.enumerate (And.right (mem_packets.mp ht)))
variable (P : Site → Word C m → Law C) (K : Word C m → Law C)
    (hP : ∀ z ∈ A, Parent.Central (zone m t) (P z)) (hK : Parent.Central (zone m t) K)
    (hw : ∑ a, W a = Report.vacuum F u η)
    (f : Words C Z → Words C A → ℝ) (a : Words C A)

local notation "L₀" => (fun _ : Site => K)
local notation "V₀" => View C (retained (zone m t) Z p v) (far (zone m t) c w)
  (zone m t) (vacant A (target m M p) T)
local notation "T₀" => Board.Input C (zone m t) c w
local notation "Y₁" => Board.Private C m t (vacant A (target m M p) T)

set_option maxHeartbeats 1700000

def probe (Q' : Space F (v₀) r A →L[ℝ] ℝ) (x₀ : Words C X₀)
    (x₁ : T₀) (x₂ : Y₁) :=
  Q' (Board.actual g l η (s.next hp) ht d W (state s hp v g l old d W η J₀ x₀) c w h b x₁ x₂)

def reward (x₀ : Words C X₀) (x₁ : T₀) (x₂ : Y₁) :=
  (retain v pad P L₀ J₀ x₀ (Roster.pull (s.next hp) a) *
    Board.subtotal (B := M₀) pad P L₀ a c w K x₁ x₂) *
  f (Roster.pull subset_union_left x₀) a

def raw (Q : Space F (v₀) r U →L[ℝ] ℝ) (D : Finset (Finset Site))
    (x : Words C U) (a : Words C A) :=
  if hd : D ∈ packets H (available H U B) then
    Q (Board.board g l η s.initial hd old d W x) * f (Roster.pull s.stops x) a
  else 0

include hj hP hK in
theorem reward_at :
    Regroup.factors p c (Roster.pay pad P a x) (Roster.pay pad L₀ a x) v w *
      f (Roster.pull s.stops x) a =
    collect (reward s hp c v w pad P K f a)
      (Action.showWord (s.ledger g.geometry hj hp ht c v w) x) :=
  congrArg (· * f (Roster.pull s.stops x) a)
    (payment s hp ht c v w pad P a x K g.geometry hj hP hK)

omit [Fintype C] in
include hj ha hQ hQ' hi in
theorem probe_at :
    Q (Action.sheet g l η s.initial (packet s hp ht c v w g.geometry ha)
      (Action.silenced η ((S₀).image Action.Port.letter) (Action.data s.initial old d W x pad))) =
    collect (probe s hp ht c v w g l h b old d W Q')
      (Action.showWord (s.ledger g.geometry hj hp ht c v w) x) :=
  measured s hp ht c v w g l h b old d W pad x hj ha hQ hQ' hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end

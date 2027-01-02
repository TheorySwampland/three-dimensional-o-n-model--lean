module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Central

/-! Expose the actual transfer identities used at the two adjacent scales and discharge them on the measured corrected update. -/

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
    (d d' : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    (pad : C) (P : Site → Word C m → Law C) (K : Word C m → Law C)
    (f : Words C Z → Words C A → ℝ)
    {Q : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ}
    {Q' : Space F (r*(1/2+δ)) r A →L[ℝ] ℝ}

local notation "J₀" => zone m t
local notation "L₀" => (fun _ : Site => K)
local notation "X₀" => retained (zone m t) Z p v

set_option maxHeartbeats 1800000

structure Update (U A : Finset Site) (Q : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ)
    (Q' : Space F (r*(1/2+δ)) r A →L[ℝ] ℝ) : Prop where
  current : Reading η o Placement.empty Q
  next : Reading η o Placement.empty Q'
  invariant : Invariant F (Flow.value F.cost F.period_pos o η.width)
  core : Roster.Core H (zone m t)
  central : ∀ y ∈ A, Parent.Central (zone m t) (P y)
  old : Parent.Central (zone m t) K
  vacuum : ∑ a, W a = Report.vacuum F u η
  expand : ∀ {M T} (hM : M ⊆ A) (ht : T ∈ packets H (available H A M))
    (a : Words C M → Space F (r*(1/2+δ)) r M) (v : Words C A),
    Q' (Board.board g l η hM ht a d' W v) =
      Q' (Board.viewed g l η hM ht a
        (assembled g η (zone m t) pad P (fun _ => K) l.edge l.small l.lattice d W A (labels H U))
        (fun z => Ordinary.row g l h z b W pad K) v)

open Block (width)
open Meet.Terminal (rule)

variable {κ₀ : Reference.Channel (width m) C} {hk : Meet.Mixing.Interior κ₀} {k : ℕ}
    {b₀ : Gap.Broad.Buffer F m u (Length.width F δ) t} {J₁ C₁ q α : ℝ}
    (y : Gap.Broad.Solution b₀ h o W hk J₁ C₁)
    (p₀ : Law C) (x : Bundle.Pair F u r)

theorem updating
    (hl : ∀ i, i ∈ U ↔ Block.index 0 m i ∈ A)
    (hP : Controlled l y p₀ d A P)
    (c : Lag.Collar F u r (r*δ/10) n) (hw : (width m:ℝ) = F.ratio.val^(n+k))
    (hQ : Reading η o Placement.empty Q) (hQ' : Reading η o Placement.empty Q')
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (ht : 0 ≤ t) (ht' : t < 1/2)
    (hK : Carrier.Spin.Central m (Gap.Local.border m t) (rule hk))
    (hu : ∑ a, W a = Report.vacuum F u η) (hx : Raise.Tracks g d x (labels H U) q α)
    (ha : ∀ z, Parent.Aligned h o k x z)
    (hs : Ordinary.Stationary h b₀.b W pad (rule hk 0) o) :
    Update g l h b₀.b d (step g l y p₀ d pad x A P q (labels H U)) W pad P (rule hk 0)
      U A Q Q' (o := o) := by
  refine ⟨hQ,hQ',hi,Roster.core g l b₀,Roster.central l hP ht ht' hK,
    Parent.is_central ht ht' hK,hu,?_⟩
  intro M T hM hT a v
  have he : Separation F (v₀) r A Placement.empty :=
    ⟨⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ _ i => Fin.elim0 i⟩
  exact Board.transfer g l y p₀ d pad x P hP hl c hw hM hT a hQ' he hi ht ht' hK hu hx ha hs v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end

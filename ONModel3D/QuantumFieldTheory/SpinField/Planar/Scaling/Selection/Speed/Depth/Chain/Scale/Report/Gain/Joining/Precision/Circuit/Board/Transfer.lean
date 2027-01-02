module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Focus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exhaust

/-! The real update, including every signed correction of an unused parent, equals the marked expansion inside the complete coarse layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (lattice Packet)
open Translation.Packet (packets mem_packets)
open Translation.Vacuum (distant)
open Parent (Length Entries)
open Cluster (Scheme)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A]
    {D : Finset (Finset Site)} {U B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)

local notation "v₀" => r*(1/2+δ)
open Report (vacuum zone)
open Roster (Words pull)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Meet.Terminal (rule)

variable {t C J α q : ℝ} {k : ℕ} {U₀ : Finset Site}
    {h : Room F u η γ} {W : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Gap.Broad.Buffer F m u (Length.width F δ) t}
    (y : Gap.Broad.Solution b h o W hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (pad : A)
    (x : Bundle.Pair F u r) (P : Site → Word A m → Law A)

local notation "d₁" => step g l y p d pad x U P q (labels H U₀)
local notation "d₂" => assembled g η (zone m t) pad P (fun _ => rule hc 0) l.edge l.small
  l.lattice d W U (labels H U₀)
local notation "W₂" => fun z => Ordinary.row g l h z b.b W pad (rule hc 0)

theorem transfer (hP : Controlled l y p d U P)
    (hl : ∀ i, i ∈ U₀ ↔ Stress.Fixed.Construction.Mesh.Root.Block.index 0 m i ∈ U)
    (c : Lag.Collar F u r (r*δ/10) n) (hw : (width m:ℝ) = F.ratio.val^(n+k))
    (hB : B ⊆ U) (hd : D ∈ packets H (available H U B))
    (old : Words A B → Space F (v₀) r B)
    {T : Space F (v₀) r U →L[ℝ] ℝ} (hT : Reading η o O T)
    (hO : Separation F (v₀) r U O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (ht : 0 ≤ t) (ht' : t < 1/2)
    (hK : Carrier.Spin.Central m (Gap.Local.border m t) (rule hc))
    (hu : ∑ a, W a = vacuum F u η) (hx : Raise.Tracks g d x (labels H U₀) q α)
    (ha : ∀ z, Parent.Aligned h o k x z)
    (hs : Ordinary.Stationary h b.b W pad (rule hc 0) o) (v : Words A U) :
    T (board g l η hB hd old d₁ W v) = T (viewed g l η hB hd old d₂ W₂ v) := by
  refine replace g l η hB hd old d₁ W hT hO hi v d₂ W₂ ?_ ?_
  · intro X hX a O' T' hO' hT'
    have he := (mem_labels.mp hX).1
    exact Exterior.transfer g h l y p d pad x q U P (labels H U₀) hP he
      (full_labels g.geometry.positive.le hl he) c hw hT' hO' hi ht ht' hK hu hx ha a
  intro z _ a O' T' hO' hT'
  exact (Ordinary.settled g l h z b.b W pad (rule hc 0) hT' hO' hi hs a).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end

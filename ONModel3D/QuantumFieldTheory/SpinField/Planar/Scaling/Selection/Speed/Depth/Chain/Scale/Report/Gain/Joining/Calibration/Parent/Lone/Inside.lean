module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow.Law

/-! A singleton may see another ordinary parent as close as one cell
away. Use the smaller support for admissibility of the same draw sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone

open Finset Network Network.Flow Acceleration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Report (zone vacuum)
open Precision.Raise (child_free child_cover Tracks)
open Cluster (Scheme child)
open Lag (Collar)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)
open Meet.Terminal (rule)
open Turn
open Precision.Circuit (Full Controlled scattered)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J T : ℝ}
    {η : Wide} {m n k : ℕ} (g : Scheme F u r H δ m n) (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (z : Site) (pad : A)
    (x : Bundle.Pair F u r) (q : ℝ)
    {M : Finset Site} {S : Finset (Finset Site)} {P : Site → Word A m → Law A}
    (hP : Controlled l y p d M P) (hz : z ∈ M) (hf : Full m {z} S)

local notation "V" => Finset.filter (fun e : Draw.Marked => Register.size (Sigma.fst e) = 1) (Draw.choices m H S (Singleton.singleton z))
local notation "L" => (fun _ : Site => rule hc 0)
local notation "f" => scattered g η (zone m t) pad P L l.edge l.small l.lattice d U M (Singleton.singleton z)
local notation "v" => Precision.Circuit.value g η (zone m t) pad P L l.edge l.small l.lattice d U M x
  (fun Y => Law.array (fun _ : ↥Y => p)) q (Singleton.singleton z)

variable (c : Collar F u r (r*δ/10) n) (hw : (width m:ℝ) = F.ratio.val^(n+k))
    {O : Family} (hO : Symmetry.Cube.Cover F (r*(1/2+δ)) O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))

include hw hO hi c hP hz hf in
set_option maxHeartbeats 1400000 in
theorem swap_narrow (ht : 0 ≤ t) (ht' : t < 1/2)
    (hK : Carrier.Spin.Central m (Gap.Local.border m t) (rule hc))
    (hu : ∑ a, U a = vacuum F u η) (hx : Tracks g d x S q T)
    (ha : ∀ i : Grid m, Aligned h o k x (address z i))
    (a : ↥({z} : Finset Site) → A) :
    view h o g.room z O r
      (linear g l y p d pad x q {z} a + ∑ e ∈ V, Draw.price e.1 • v e a) =
    view h o g.room z O r (∑ e ∈ V, Draw.price e.1 • f e a) := by
  have hs (i : Grid m) : {address z i} ∈ S := hf z rfl i (mem_singleton_self _)
  have h₁ := Narrow.raw_law g l y p d z pad x q c hw hO hi (is_central ht ht' hK)
    hu ha (a := q^2) (fun i => hx.sum _ (hs i)) (a ⟨z,mem_singleton_self _⟩)
  rw [linear_single,map_add]
  change view h o g.room z O r (row g l y p d z pad x q (a ⟨z,mem_singleton_self _⟩)) + _ = _
  rw [h₁,← settle g l y p d z pad x q hP hz hf a,map_sub,sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone
end

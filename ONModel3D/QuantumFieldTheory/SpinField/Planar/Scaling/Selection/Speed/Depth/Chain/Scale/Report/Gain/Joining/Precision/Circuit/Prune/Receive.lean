module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Mount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.JointLoad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Idle

/-! The retained state is the original measured graph on its enlarged slot list, multiplied by the true scalar ticket. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained coreSites)
open Raise (Touched Record)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X Y I V : Finset Site} {p : Marked}
    (s : Scope m U A B Z M) (hp : p.1 ∈ packets H (available H U B))
    (v : ↥(options m (A \ M) p)) (hI : I ⊆ target m M p)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "D₀" => discarded m p v.val
set_option maxHeartbeats 1100000
local notation "X₀" => place J Z I p v
open Network Network.Flow
open Letter.Period.Magnetic
open Slot (Mass Room)
open Support (Space)
open Parent (Length Entries)
open Initial.Place (Invariant)
open Exterior (Reading Separation)
variable {κ : Type} {F : Frame κ} {n : ℕ} {u r δ : ℝ} {o : F.Tables}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (prior : Words C B → Space F (r*(1/2+δ)) r B)
    (d d' : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    [Fintype C] (pad : C) (P : Site → Word C m → Law C) (K : Word C m → Law C)
local notation "v₀" => r*(1/2+δ)
variable (η : Wide) (w : Finset Site → ℝ)
local notation "D₁" => Arrival.active (And.right (mem_packets.mp hp)) v
local notation "U₀" => Board.vacant (place J Z I p v) B (Subtype.val v)
variable {T R : Finset Site}
    (h : Division (Board.vacant (place J Z I p v) B v.val) T R)
    (z : Words C B) (y : Touched C (Arrival.active (mem_packets.mp hp).2 v))
    (c : Words C T) (e : Words C R)
local notation "X₁" => slice s hp v pad h z y c e
local notation "L₀" => (fun _ : Site => K)
local notation "X₂" => slice s hp v pad h z y c (fun _ => pad)
variable (hf : Disjoint (coreSites J I) R)
    (hP : ∀ i ∈ I, Parent.Central J (P i)) (hK : Parent.Central J K)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → Route}
    (a : Input F u (r*(1/2+δ)) r D → Space F (r*(1/2+δ)) r B)
    (ξ : Input F u (r*(1/2+δ)) r D)
local notation "a₀" => raised g l η (old s v J I) (packet hp v J I Z) (fits s hp v hI g J) a
local notation "y₀" => (fun i => d (site D₁ i) (y i))
local notation "b₀" => batch D D₁ U₀

omit [Fintype ι] [DecidableEq ι] in
theorem raised_load (τ : ∀ i, Space F (v₀) r (site D₁ i))
    (d₁ : Words (Mass F u) T) (d₂ : Words (Mass F u) R) :
    a₀ (load D₁ ξ τ (h.merge d₁ d₂)) =
      mount s hp v hI g l η h (a ξ) τ d₁ d₂ := rfl

theorem slot_law (ha : Realized g η D a) :
    Realized g η b₀ a₀ :=
  realized_next g l η (old s v J I) (packet hp v J I Z) ha (fits s hp v hI g J)

omit [Fintype ι] [DecidableEq ι] in
include hf hP hK in
theorem mounted_load (b : Words C M₀) (t : ℝ) (hu : prior z = t • a ξ) :
    resize s hp v hI g l prior d W pad P K η J X₁ w b =
      (ticket s hp v pad P K w h z y c b * t) •
        a₀ (load D₁ ξ y₀ (h.merge (W ∘ c) (W ∘ e))) := by
  rw [raised_load,mounted s hp v hI g l prior d W pad P K η w h z y c e hf hP hK,
    hu,mount_smul,mul_smul]

omit [Fintype C] in
theorem loaded_price (G : Finset ι) :
    (∏ i ∈ h.charged v.val G, ‖load D₁ ξ y₀ (h.merge (W ∘ c) (W ∘ e)) i‖) =
      ((∏ i ∈ Gᶜ, ‖ξ i‖) * Arrival.amount d D₁ y) * expense W c :=
  h.load_norm G D₁ ξ y₀ (W ∘ c) (W ∘ e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Mount

/-! Separate the charged choices from the single joint sum over unmodified stopped letters. -/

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
    {U B A Z M X Y I V : Finset Site} {p : Marked} {D : Finset (Finset Site)}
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

include hf hP hK in
theorem dispatch
    (f : Words C X₀ → Words C M₀ → ℝ) (Q : Space F (v₀) r M₀ →L[ℝ] ℝ) :
    (∑ x, ∑ a, Q (resize s hp v hI g l prior d W pad P K η J x w a) * f x a) =
      ∑ z, ∑ y, ∑ c, ∑ a, ticket s hp v pad P K w h z y c a *
        ∑ e, Q (mount s hp v hI g l η h (prior z) (fun i => d (site D₁ i) (y i))
          (W ∘ c) (W ∘ e)) * f (slice s hp v pad h z y c e) a := by
  rw [slice_sum s hp v pad h]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by
    rw [mounted_at s hp v hI g l prior d W pad P K η w h z y c e hf hP hK,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end

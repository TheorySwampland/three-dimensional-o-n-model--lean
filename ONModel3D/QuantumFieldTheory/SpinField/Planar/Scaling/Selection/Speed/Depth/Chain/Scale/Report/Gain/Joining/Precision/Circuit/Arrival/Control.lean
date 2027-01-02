module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Guard

/-! For the guarded physical rule the correction is priced by its own inputs, without a comparison to the activity of its marker. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained)
open Raise (Touched Record)
open Network Network.Flow
open Parent (Entries)
open Support (Space)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target retain Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} [Fintype C] {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X : Finset Site} {p : Marked}
    (v : ↥(options m (A \ M) p)) (pad : C)
    (P : Site → Word C m → Law C) (K : Word C m → Law C)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "L₀" => (fun _ : Site => K)
local notation "D₀" => discarded m p v.val
local notation "E₀" => Raise.marked (target m M p) (discarded m p v.val)
set_option maxHeartbeats 1100000
open Real (exp)
variable {κ : Type} {F : Frame κ} {r u δ : ℝ} {k t : ℝ}
    (d : Entries C F (r*(1/2+δ)) r) (w : Finset Site → ℝ)

local notation "s₀" => Register.size (Sigma.fst p)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (envelope envelope_pos)

variable {i N : ℕ} {q q₁ L T c : ℝ} {S : Finset (Finset Site)} (hp : Packet H p.1)
local notation "W₀" => envelope m N q₁ L i
local notation "R₁" => (((width m:ℝ)^N)⁻¹)
local notation "X₁" => (fun v : ↥(options m (A \ M) p) => Touched C (active hp v))
open Slot (Mass Room)
open Parent (Length)
open Meet.Terminal (rule)

variable {η : Wide} {γ L₃ t₀ G₀ ε J₀ : ℝ} (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {W : C → Mass F u}
    {K₀ : Reference.Channel (width m) C} {hc₀ : Meet.Mixing.Interior K₀}
    {b₀ : Gap.Broad.Buffer F m u (Length.width F δ) t₀}
    (y : Gap.Broad.Solution b₀ h o W hc₀ J₀ L₃)
    (p₀ : Law C) (cap : Experiment.Capacity hc₀ J₀ ε G₀)
local notation "c₀" => Circuit.allowance l η C J₀
local notation "P₀" => corrected l y p₀ d cap
local notation "w₀" => envelope m N q₁ (reserve k c₀ T * ‖t‖) i

theorem controlled (ha : Fast.On q S d (T * ‖t‖ * R₁^i))
    (ht : 0 ≤ T) (ht' : 0 < ‖t‖) (hq₁ : 0 < q₁) (hk : 0 ≤ k) (hq : exp k * q₁ ≤ q)
    (hS : p.1 ⊆ S) (hs : Safe l h m ε d) (ho : ∀ z, {z} ∉ S → d {z} = 0)
    (x : ∀ v : ↥(options m (A \ M) p), Touched C (active hp v) → Words C (retained J Z p v)) :
    (∑ v, ∑ a, ∑ z, |scalar v pad P₀ (rule hc₀ 0) w₀ J (x v a) z| * amount d (active hp v) a) ≤
      exp (-k * (s₀:ℝ)) := by
  have hr := Register.width_real m
  exact normalized pad P₀ (rule hc₀ 0) d hp ha (mul_nonneg ht ht'.le)
    (allowance_nonneg l y) hq₁ hk hq (mul_pos (reserve_pos ht) ht')
    (reserve_le k c₀ T t) hS
    ((guard_controlled l y p₀ d A cap hs).bound ha (by positivity) ho) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Control

/-! Sum the true new activity and row expenses for the reduced branch. No old location or ordinary child assignment contributes to this exponential price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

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
    {U B A Z M X I : Finset Site} {p : Marked}
    (v : ↥(options m (A \ M) p)) (pad : C)
    (P : Site → Word C m → Law C) (K : Word C m → Law C)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "L₀" => (fun _ : Site => K)
local notation "D₀" => discarded m p v.val
local notation "E₀" => Raise.marked (target m M p) (discarded m p v.val)
set_option maxHeartbeats 1100000
open Real (exp)
open Arrival (reserve reserve_le active amount amount_sum amount_nonneg)
variable {κ : Type} {F : Frame κ} {r u δ : ℝ} {k t : ℝ}
    (d : Entries C F (r*(1/2+δ)) r) (w : Finset Site → ℝ)

local notation "s₀" => Register.size (Sigma.fst p)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (envelope envelope_pos)

variable {i N : ℕ} {q q₁ L T c : ℝ} {S : Finset (Finset Site)} (hI : I ⊆ target m M p) (hp : Packet H p.1)
local notation "W₀" => envelope m N q₁ L i
local notation "R₁" => (((width m:ℝ)^N)⁻¹)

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
local notation "w₀" => envelope m N q₁ L i

include hI in
theorem controlled (ha : Fast.On q S d (T * ‖t‖ * R₁^i))
    (ht : 0 ≤ T) (hL : 0 < L) (hl : reserve k c₀ T * ‖t‖ ≤ L)
    (hq₁ : 0 < q₁) (hk : 0 ≤ k) (hq : exp k * q₁ ≤ q)
    (hS : p.1 ⊆ S) (hs : Safe l h m ε d) (ho : ∀ z, {z} ∉ S → d {z} = 0)
    (x : ∀ v : ↥(options m (A \ M) p), Touched C (Arrival.active hp v) → Words C (place J Z I p v)) :
    (∑ v, ∑ a, ∑ z, |scalar v pad P₀ (rule hc₀ 0) w₀ J (x v a) z| * Arrival.amount d (Arrival.active hp v) a) ≤
      exp (-k * (s₀:ℝ)) := by
  have hr := Register.width_real m
  have hC := allowance_nonneg l y
  have h₁ : 0 ≤ T * ‖t‖ * R₁^i := by positivity
  have h₂ := mul_nonneg hC h₁
  have h₃ := (guard_controlled l y p₀ d A cap hs).bound ha h₁ ho
  have h₄ : ∀ X, 0 < w₀ X := envelope_pos hq₁ hL
  refine Arrival.sum_bound fun v => ?_
  simp only [← sum_mul]
  refine (sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right
    (scalar_sum v hI pad P₀ (rule hc₀ 0) w₀ h₄ h₂ h₃ (x v a))
    (Arrival.amount_nonneg d (Arrival.active hp v) a))).trans ?_
  rw [← mul_sum,Arrival.amount_sum,mul_assoc]
  refine Arrival.weight d w₀ v h₄ h₂ ?_
  intro X hX
  have hb := Arrival.covered (c := c₀) d v ha h₁ hq₁ hk hq hS hX
  exact Arrival.discount (hp.connected X hX).1 hq₁ hb (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((reserve_le k c₀ T t).trans hl) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end

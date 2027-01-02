module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Kernel

/-! Estimate the normalized scalar in the genuine retained term before applying any position change to its graph. -/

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
variable {κ : Type} {F : Frame κ} {r u : ℝ} {k t : ℝ}
    (d : Entries C F u r) (w : Finset Site → ℝ)

local notation "s₀" => Register.size (Sigma.fst p)

def scalar (J : Finset (Grid m)) (x : Words C (retained J Z p v)) (a : Words C M₀) :=
  (∏ X ∈ p.1, w X)⁻¹ * retain v pad P L₀ J x a

theorem scalar_sum (hw : ∀ X, 0 < w X)
    (ht : ∀ y ∈ A, ∀ z, ∑ a, |(P y z).mass a - (K z).mass a| ≤ t)
    (x : Words C R₀) :
    ∑ a, |scalar v pad P K w J x a| ≤ (∏ X ∈ p.1, w X)⁻¹ * t^(p.1 \ v.val).card := by
  have h₀ := (inv_pos.mpr (prod_pos (s := p.1) (fun X _ => hw X))).le
  simp only [scalar,abs_mul,abs_of_nonneg h₀,← mul_sum]
  exact mul_le_mul_of_nonneg_left (adjusted v pad P K ht x) h₀

theorem field (hw : ∀ X, 0 < w X) (ht : 0 ≤ t)
    (hc : ∀ y ∈ A, ∀ z, ∑ a, |(P y z).mass a - (K z).mass a| ≤ t)
    (he : ∀ X ∈ p.1, quote d t v.val X ≤ w X * ((1/2) * exp (-k * (X.card:ℝ))))
    (hD : Packet H v.val) (x : Touched C hD → Words C R₀) :
    (∑ y, ∑ a, |scalar v pad P K w J (x y) a| * amount d hD y) ≤
      (1/2)^p.1.card * exp (-k * (s₀:ℝ)) := by
  simp only [← sum_mul]
  refine (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right
    (scalar_sum v pad P K w hw hc (x y)) (amount_nonneg d hD y))).trans ?_
  rw [← mul_sum,amount_sum,mul_assoc]
  exact weight d w v hw ht he

variable (hp : Packet H p.1)

include hp in
theorem active (v : ↥(options m (A \ M) p)) : Packet H v.val :=
  hp.mono (mem_options.mp v.property).1

theorem all_fields (hw : ∀ X, 0 < w X) (ht : 0 ≤ t)
    (hc : ∀ y ∈ A, ∀ z, ∑ a, |(P y z).mass a - (K z).mass a| ≤ t)
    (he : ∀ v : ↥(options m (A \ M) p), ∀ X ∈ p.1,
      quote d t v.val X ≤ w X * ((1/2) * exp (-k * (X.card:ℝ))))
    (x : ∀ v : ↥(options m (A \ M) p), Touched C (active hp v) → Words C (retained J Z p v)) :
    (∑ v, ∑ y, ∑ a, |scalar v pad P K w J (x v y) a| * amount d (active hp v) y) ≤
      exp (-k * (s₀:ℝ)) :=
  sum_bound fun v => field v pad P K d w hw ht hc (he v) (active hp v) (x v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival
end

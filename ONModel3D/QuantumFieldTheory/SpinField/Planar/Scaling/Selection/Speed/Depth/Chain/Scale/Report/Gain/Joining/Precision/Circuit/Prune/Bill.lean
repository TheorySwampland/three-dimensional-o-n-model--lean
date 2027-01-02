module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Idle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Mount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Budget

/-! Pay once for real new inputs, allowing a different fixed set of ordinary and changed letters for each choice. -/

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
local notation "U₀" => vacant (place J Z I p v) B (Subtype.val v)
open Real (exp)
open Arrival (active amount amount_nonneg)
local notation "V₀" => options m (A \ M) p

variable {T R : ↥(options m (A \ M) p) → Finset Site}
    (h : ∀ v : ↥(options m (A \ M) p),
      Division (Board.vacant (place J Z I p v) B v.val) (T v) (R v))
    (z : Words C B) (cost : ↥(options m (A \ M) p) → ℝ)
    {k G : ℝ}

local notation "s₀" => Register.size (Sigma.fst p)
local notation "D₂" => And.right (mem_packets.mp hp)

def bill (v : ↥(V₀)) (y : Touched C (Arrival.active D₂ v)) (c : Words C (T v)) (a : Words C M₀) :=
  cost v * expense W c * (|ticket s hp v pad P K w (h v) z y c a| * Arrival.amount d (Arrival.active D₂ v) y)

include h s z in
theorem paid (hG : 0 ≤ G) (hcost : ∀ v, 0 ≤ cost v)
    (hval : ∀ v, cost v * Activity.size W ^ (T v).card ≤ G)
    (hc : Covered (A := A) (M := M) hp d pad P K w k J Z I) :
    (∑ v, ∑ y, ∑ c, ∑ a, bill s hp d W pad P K w h z cost v y c a) ≤
      G * exp (-k * (s₀:ℝ)) := by
  let _ : Nonempty C := ⟨pad⟩
  let p₀ (v : ↥(V₀)) (c : Words C (T v)) := cost v * expense W c
  let f (v : ↥(V₀)) (c : Words C (T v)) :=
    ∑ y, ∑ a, |ticket s hp v pad P K w (h v) z y c a| * Arrival.amount d (Arrival.active D₂ v) y
  have h₁ (v : ↥(V₀)) : (∑ c, p₀ v c) ≤ G := by
    unfold p₀
    rw [← mul_sum,expenses]
    exact hval v
  have h₂ (c : ∀ v, Words C (T v)) : (∑ v, f v (c v)) ≤ exp (-k * (s₀:ℝ)) :=
    hc (fun v y => slice s hp v pad (h v) z y (c v) (fun _ => pad))
  refine le_trans ?_ (combine_prices hG p₀ f
    (fun v c => mul_nonneg (hcost v) (expense_nonneg W c))
    (fun v _ => sum_nonneg fun y _ => sum_nonneg fun _ _ =>
      mul_nonneg (abs_nonneg _) (Arrival.amount_nonneg d (Arrival.active D₂ v) y)) h₁ h₂)
  refine le_of_eq (sum_congr rfl fun v _ => ?_)
  rw [sum_comm]
  simp only [bill,p₀,f,mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end

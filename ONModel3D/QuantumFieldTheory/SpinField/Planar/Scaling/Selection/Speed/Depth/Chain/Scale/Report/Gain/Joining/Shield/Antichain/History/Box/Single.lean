module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Box.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Ordinary
import Mathlib.Tactic.Ring

/-! In a complete physical box the all-empty continuation of every one-level observation converges to the same stationary field test, using the actual normalized bottom pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Box

open Network Network.Flow Finset
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Letter.Period.Magnetic.Report (zone)
open Letter.Period.Magnetic.Packing (Grid)
open Acceleration.Support (Space)
open Acceleration.Cluster (Scheme)
open Calibration.Parent (Length Entries)
open Precision.Circuit
open Precision.Circuit.Roster (Words)
open Precision.Partition (Objects)
open Translation.Packet (packets empty_packet)
open Turn.Draw (Marked)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {κ B : Type} {F : Frame κ} {u v r H δ : ℝ} {m a j N : ℕ}
    {L : Experiment.Layout m} {A : Finset L.Index}
    {U V Y : Finset Site}

set_option maxHeartbeats 1200000

open Filter
open scoped Topology
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Report (vacuum)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Circuit.Exterior (Reading)
open Precision.Circuit.Board (pressure)
open Precision (Activity)
variable [Fintype B] (g : Scheme F u r H δ m a)
    (l : Length F u r δ) (η : Wide) (W : B → Slot.Mass F u)
    (Q : ∀ X, Space F (r*(1/2+δ)) r X →L[ℝ] ℝ)
    (d : ℕ → ℕ → Entries B F (r*(1/2+δ)) r)
    (pad : B) (K : ℕ → Rules B m) (base : Word B m → Law B) (p : Law B)
    (τ : ℝ) (D : ℕ → ℕ) (k M : ℕ) (q₁ K₀ : ℝ)
local notation "C" => course g l η W Q d pad K base p τ D k M q₁ K₀
local notation "R₀" => (((width m:ℝ)^M)⁻¹)

variable {o : F.Tables} {K₃ q t : ℝ}
    (hQ : ∀ X, Reading η o Placement.empty (Q X))
    (hv : ∑ y, W y = vacuum F u η)
    (hq : 1 ≤ q) (hw : Activity.size W ≤ K₃)
    (ha : ∀ n i, i ≤ D n → Precision.Fast.On q (Precision.Circuit.labels H (boxes m (D n) k i))
      (d n i) (t*(((width m:ℝ)^M)⁻¹)^i)) (ht : 0 ≤ t)
    (hM : 0 < M) (hD : Tendsto D atTop atTop)

open Calibration
open Precision.Circuit.Transmit (Update)
open Reference
open Letter.Period.Magnetic.Recovery (reprice)
variable {γ : ℝ} (h : Slot.Room F u η γ)
    (b : Gap.Physical.Block F m u τ)
    (hu : ∀ n j, j < D n → Update g l h b (d n j) (d n (j+1)) W pad
      (K n j) base (boxes m (D n) k j) (boxes m (D n) k (j+1))
      (Q (boxes m (D n) k j)) (Q (boxes m (D n) k (j+1))) (o := o))
    (hm : 0 < m) (hb : 2 ≤ (width m:ℝ)) (hη : η.val ≤ 1/10) (hl : Placement.loss F η.val ≤ 1)
variable [MeasurableSpace B] [MeasurableSingletonClass B]
    {θ : Wide} {Y₀ : B → Slot.Mass F u} {o' : F.Tables} {x : Table.Map F.Tone}
    {ν : Letters B} (hp : 0 < u) (hθ : η.val ≤ θ.val)
    (hW : W = reprice (F := F) (le_refl u) hθ ∘ Y₀)
    (hs : Flow.value F.cost F.period_pos o η.width =
      Flow.value F.cost F.period_pos (F.put o' θ.width x) θ.width)
    (hf : ∀ t : Letter.Pattern B, Letter.Period.Magnetic.Cylinder.read g.protect
      g.small θ o' x (Letter.Period.Magnetic.Cylinder.alphabet g.protect hp
        g.small θ Y₀ t) = Letter.frequency ν t)
    (hν : ∀ S y, 0 < entries ν S y)
    {S : Finset Site} {R : ℕ} (f : Words B S → ℝ)

include hQ hq hw ha ht hu hm hb hη hl hW hs hf in
theorem quiet_bound (hr : S ⊆ box R) (hF : ∀ y, |f y| ≤ 1)
    (n : ℕ) (hi : j < D n) (ht' : t*R₀^(D n) ≤ 1)
    (e : ∀ z ∈ S, (j,z) ∈ L.nodes) (z : ↥L.nodes → B)
    (hc : (C n).Covered (single e) (D n)) :
    |(C n).quietValue (single_node e) (testAt e f) hc z j -
      (Meet.Taylor.table ν hν S).mean f / (C n).pressure| ≤
      residual g l η W Q d pad K base p τ D k M q₁ K₀ S R t K₃ n := by
  have h₀ := (C n).quiet_error hi z h b hQ (hu n) hm hb hη hl e hc f hr hF hq
    (ha n (D n) le_rfl) (mul_nonneg ht (pow_nonneg (inv_nonneg.mpr
      (pow_nonneg (Nat.cast_nonneg _) _)) _)) ht' hw
  have h₁ := (C n).observed_mean f hp hθ hW hs hf (hu n j hi).invariant (hQ S) hν j
  rw [h₁,last] at h₀
  refine h₀.trans_eq ?_
  have he : (C n).prefactor K₃ S.card R (box k) =
      (C 0).prefactor K₃ S.card R (box k) := rfl
  rw [he,residual]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Box
end

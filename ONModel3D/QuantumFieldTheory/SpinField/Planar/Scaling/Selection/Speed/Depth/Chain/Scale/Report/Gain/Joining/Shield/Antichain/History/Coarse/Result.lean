module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Box.Endpoint

/-! The one-level physical experiment has a uniform terminal bound on each fixed support. This estimate precedes any simultaneous multi-ball estimate. -/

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

open Real (log)
open Precision.Circuit.Board (terminalRate)
open Shield.Terminal.Decay (rate_zero)
variable {k₁ : ℝ}
    (hpaid : ∀ n j, j < D n → ∀ {p' : Marked} {Y V Z' I : Finset Site},
      I ⊆ Transmit.target m Y p' →
      ∀ h' : p'.1 ∈ packets H (Board.available H (boxes m (D n) k j) V),
        Prune.Covered (A := boxes m (D n) k (j+1)) (M := Y) h' (d n j) pad (K n j)
          base (envelope m (M+32) q₁ K₀ j) k₁ (zone m τ) Z' I)

open Calibration
open Precision.Circuit.Transmit (Update)
open StatisticalMechanics (eventually_subset_box)
variable {γ : ℝ} (h : Slot.Room F u η γ)
    (b : Gap.Physical.Block F m u τ)
    (hu : ∀ n j, j < D n → Update g l h b (d n j) (d n (j+1)) W pad
      (K n j) base (boxes m (D n) k j) (boxes m (D n) k (j+1))
      (Q (boxes m (D n) k j)) (Q (boxes m (D n) k (j+1))) (o := o))
    (hb : 2 ≤ (width m:ℝ)) (hη : η.val ≤ 1/10) (hl : Placement.loss F η.val ≤ 1)
variable [MeasurableSpace B] {T : ℕ → Translation.Tilt (Word B m)}
local notation "rad" => (fun n => Experiment.reach m (D n) k)
local notation "tree" => (fun n => charts (T n) (rad n) n)

include hQ hv hq hw ha ht hD hpaid hu hb hη hl in
set_option maxHeartbeats 2400000 in
theorem fixed_terminal (h₂₆ : 26 < M) (hk₁ : 4*log (width m:ℝ) ≤ k₁) :
    ∀ S : Finset Site, S.Nonempty → ∀ f : Words B S → ℝ, (∀ y, |f y| ≤ 1) →
      ∃ Z ≥ (0:ℝ), ∀ i : ℕ, ∀ᶠ n in atTop, ∀ e : ∀ y ∈ S, (i,y) ∈ (tree n).nodes,
        terminalBound g l η W Q d pad K base p τ D k M q₁ K₀ f (T:=T) Z n i e := by
  intro S _ f hF
  obtain ⟨R,hR⟩ := (eventually_subset_box S).exists
  let Z₀ := (C 0).starting R S.card
  have hz : 0 ≤ Z₀ := (C 0).starting_nonneg ..
  refine ⟨(C 0).finalCharge k Z₀,(C 0).finalCharge_nonneg k hz,fun i => ?_⟩
  have hm := Nat.zero_lt_of_lt h₂₆
  have hp := pressure_half g l η W Q d pad K base p τ D k M q₁ K₀
    hQ hv hq hw ha ht hm hD
  have hres := coarse_remainder (B:=B) (H:=H) η Q D k M hD hb h₂₆ Z₀ K₃ t
  filter_upwards [hp,hres,(vanishing g D M hm hD t).eventually_le_const zero_lt_one,
    hD.eventually (eventually_gt_atTop i)] with n hp₀ hres₀ ht₀ hi e hc V E hE
  have hfund := funded g l η W Q d pad K base p τ D k M q₁ K₀ hpaid n (single e)
  have hs := ((C n).visited_control (k:=k) E (fun _ => pad) h b hQ hv (hu n)
    hb hη hl hk₁ e hc hfund f hR hF hE).2.2 hi
  have htn : 0 ≤ t*R₀^(D n) :=
    mul_nonneg ht (pow_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)) _)
  exact (C n).stable_value (single_node e) (testAt e f) E hQ hv
    (fun x hx => (single_height e x hx).trans_lt hi) (testAt_bound e hF)
    hq (ha n _ le_rfl) htn ht₀ hw (one_le_two.trans hb) hz hs
    (last g l η W Q d pad K base p τ D k M q₁ K₀ n) hp₀ hres₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Box
end

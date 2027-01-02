module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Box.Charts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Limit.Local

/-! The installed rule keeps its original order. The activated envelope gives half a width exponent to the terminal packets and keeps the other half for the growing box. -/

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
variable [Nonempty B] {T : ℕ → Translation.Tilt (Word B m)}
    (he : ∀ᶠ n in atTop, (T n).zone = box (Experiment.reach m (D n) k))
    (hn : ∀ᶠ n in atTop, n ≤ D n) (h₃ : 3 < M)
    (hq₁ : 0 < q₁) (hK : 0 < K₀) {Z : ℝ}
local notation "rad" => (fun n => Experiment.reach m (D n) k)
local notation "tree" => (fun n => charts (T n) (rad n) n)

open Precision.Chart (valuation represents exposed)
open StatisticalMechanics (eventually_subset_box)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : ∀ n : ℕ, ContinuousMultilinearMap ℝ (fun _ : ↥(box (Experiment.reach m (D n) k)) => E) ℝ)
    (G : ∀ n : ℕ, ↥(box (Experiment.reach m (D n) k)) → B → E)

open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)
open Calibration (Adjustment)
open Translation (Positive)
open Translation.Packet (capacity)
open Real (log exp)

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {k₁ : ℕ} {J₀ : Channel (width m) B} {β : Group3 →* Equiv.Perm B}
    {hc : Meet.Mixing.Interior J₀} {L₁ δ₁ H₁ : ℝ} {P : Adjustment B E' m k₁}
    {cap : Experiment.Capacity hc L₁ δ₁ H₁} (E₀ : Experiment.Installed cap P p β (M+1) (atTop : Filter ℕ))
    {s ε c : ℝ} {w : ℕ} (J : Word B m → Law B)
    (U₀ : ∀ n : ℕ, ↥(box (Experiment.reach m (D n) k)) → Word B m → E)
local notation "β₀" => (width m:ℝ)

include hQ hv hq hw ha ht hD hu hm hb hη hl hW hs hf he hn h₃ hq₁ hK in
set_option maxHeartbeats 2400000 in
theorem installed_restricted (hK₀ : K = E₀.rules)
    (ho : ∀ᶠ n in atTop, Positive (T n) s)
    (hr : ∀ᶠ n in atTop, represents (O n) J (U₀ n)
      (fun i => Precision.Chart.price (T n) s i.val) (G n))
    (hx : ∀ᶠ n in atTop, ∀ x : ↥(box (rad n)) → Word B m,
      O n (fun i => U₀ n i (x i)) = exposed (T n) s (box (rad n)) x)
    (hH : 0 ≤ H) (hw₀ : capacity H ≤ w) (hZ : 0 ≤ Z)
    (h₁ : Precision.Count.constant H * exp (2-log (q₁^2)) ≤ 1/2)
    (hc₁ : Translation.Packet.allowance m H*K₀ ≤ c)
    (hc₀ : ∀ i : ℕ, ∀ S : Finset Site, S ⊆ box ((1+i)^2) → S.Nonempty → (S.card:ℝ)*R₀^i ≤ ε →
      ∀ f : Words B S → ℝ, (∀ y, |f y| ≤ 1) →
      ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ e : ∀ y ∈ S, (i,y) ∈ (tree n).nodes,
          let w : Words B (box (rad n)) → ℝ := central (K n) (single_node e) (testAt e f)
          |valuation (O n) (G n) w / valuation (O n) (G n) (fun _ => 1) -
            (C n).source (box (rad n)) w / (C n).source (box (rad n)) (fun _ => 1)| ≤ u n)
    (hB : ∀ i : ℕ, ∀ S : Finset Site, S ⊆ box ((1+i)^2) → S.Nonempty → (S.card:ℝ)*R₀^i ≤ ε →
      ∀ f : Words B S → ℝ, (∀ y, |f y| ≤ 1) →
      ∀ᶠ n in atTop, ∀ e : ∀ y ∈ S, (i,y) ∈ (tree n).nodes,
        terminalBound g l η W Q d pad K base p τ D k M q₁ (K₀ * (β₀^(i/2))⁻¹) f (T:=T) Z n i e) :
    Precision.Restricted Site T s J id (fun i => rule (E₀.series.interior i) 0) hν w M ε c Z := by
  subst K
  have ht₀ : Tendsto rad atTop atTop :=
    tendsto_atTop_mono (fun _ => Experiment.reach_grows hm k _) hD
  refine approximate_restricted E₀ J O U₀ G (fun n => (course g l η W Q d pad E₀.rules base p τ D k M q₁ K₀ n).pieces) ht₀ hD
    (he.mono fun _ he' => he'.subset) ho hr hx hH hw₀ hZ
    (.of_forall fun n i _ => connected g l η W Q d pad E₀.rules base p τ D k M q₁ K₀ n i)
    hq₁ h₁ hK.le hb (Nat.zero_lt_of_lt h₃) hc₁ ?_
  intro i S hsize hS hi f hF
  have hk₀ : 0 < K₀ * (β₀^(i/2))⁻¹ :=
    mul_pos hK (inv_pos.mpr (pow_pos (zero_lt_two.trans_le hb) _))
  exact close g l η W Q d pad E₀.rules base p τ D k M q₁ (K₀ * (β₀^(i/2))⁻¹) hQ hv hq hw ha ht hD h b hu
    hm hb hη hl hp hθ hW hs hf hν f he hn h₃ hq₁ hk₀ O G i hF
    (hc₀ i S hsize hS hi f hF) (hB i S hsize hS hi f hF)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Box
end

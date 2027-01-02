module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Common

/-! Choose one real interval for both the stage and its charged arrival across all the selected directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel

open Filter Network Network.Flow Acceleration Calibration
open Network.Eliminate (low)
open Slot (scale)
open High (Supply)
open Parent (Length)
open Acceleration.Menu (Column Signal)
open Precision.Seed.Bare (Rooted)
open Turn.Draw.Local (Panel)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {X : Supply κ Q Δ p d u η}
    {M a n m j i b k ℓ : ℕ} {H δ C σ T P D B K₁ K₂ K₃ q t : ℝ}
    {A : Type} [Fintype A] {s : Signal A X.F u Δ σ}
    {h : Slot.Room X.F u θ (X.F.ratio.val^3)} {hw : η.val ≤ θ.val}
    {z : Column X s h hw (scale X.F ℓ).val m j i b k C T}
    {g : Cluster.Scheme X.F u (scale X.F ℓ).val H δ m a}
    {hp : Cluster.Paid X.F η a m H ((X.F.ratio.val^(a+n))^(3-d)) q}
    {V : Type} (curve : V → ℝ → Table.Map X.F.Tone)
    (I : V → Rooted X.F ((scale X.F ℓ).val*(1/2+δ)) (scale X.F ℓ).val H η θ B)
    (l : Length X.F u (scale X.F ℓ).val δ)
    {J₀ t₀ cost K₀ k₁ : ℝ}

local notation "r" => Subtype.val (scale X.F ℓ)
local notation "L" => Precision.Seed.allowance θ (K₁+K₂)
local notation "R₀" => (((width m:ℝ)^M)⁻¹)
local notation "op" => fun v : V => Euclidean.constant (Precision.Seed.Bare.Rooted.system (I v) C L g.geometry.positive.le)
local notation "B₀" => Start.factor (Rooted.ceiling θ B C L) (θ.val-η.val)
local notation "A₀" => (‖X.m.lift n‖ + 1)
local notation "D₀" => Parent.ceiling X.F η r (Letter.Period.Magnetic.Report.zone m t₀) K₃ a
local notation "c₀" => Circuit.allowance l η A J₀
local notation "price" => fun c : ℝ =>
  Fast.charge (Precision.Seed.budget A B₀ (max 1 c)) D₀ (A₀*c) R₀

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1400000

private theorem scalar_charge (hK : 0 < K₀) (y : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, y*‖t‖ ≤ K₀ := by
  have h : ContinuousAt (fun t : ℝ => y*‖t‖) 0 :=
    continuousAt_const.mul continuousAt_id.norm
  exact (h.eventually (gt_mem_nhds (show y*‖(0:ℝ)‖ < K₀ by simpa using hK))).mono fun _ ht =>
    le_of_lt ht

theorem common_charge
    (Y : ∀ v : V, Panel X z g (op v) hp (curve v) M P D)
    (hc : ∀ v, (Y v).costBound = cost) (hK : 0 < K₀) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ v : V,
      let W₀ := price (Y v).costBound
      W₀ * ‖t‖ ≤ K₀ ∧ Arrival.reserve k₁ c₀ W₀ * ‖t‖ ≤ K₀ := by
  filter_upwards [scalar_charge hK (price cost),
    scalar_charge hK (Arrival.reserve k₁ c₀ (price cost))] with t h₁ h₂ v
  rw [hc v]
  exact ⟨h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel
end

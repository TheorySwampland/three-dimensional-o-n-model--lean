module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel.Direction

/-! The same angular neighborhood controls every guarded step, including the initial seed size and the common activity charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs BlockDepth)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1400000

open Acceleration (stop full)
open Turn.Draw.Local (Panel)
open Precision.Seed (Rows Small along)
open Precision.Seed.Bare (Rooted)
open Acceleration.Support (Space)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)


open Acceleration.Euclidean (limit_scale seed_radius same_allowance allowance_pos)
open Turn

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (direction : V → E) (curve : E → Table.Map X₀.F.Tone)
    (o : V → Program X₀.F r H δ η θ C)
    (Y : ∀ v, Panel X₀ z g (o v) hp (fun t : ℝ => curve (t • direction v)) M P D)
    (hv : ∀ v, ‖direction v‖ ≤ 1)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) {K B : ℝ}
    (hk : ∀ v, (Y v).costBound = K) (hb : ∀ v, (o v).base.bound = B)
    (hc : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, (Y v).Controlled t)

local notation "curve₀" => (fun v => fun t : ℝ => curve (t • direction v))
local notation "A₀" => (‖X₀.m.lift n‖ + 1)
local notation "x₀" => (fun v t m₀ c => Turn.Draw.Local.Panel.vector (Y v) m₀ t c)
local notation "X₀'" => (fun v t m₀ c => Turn.Draw.Local.Panel.array (Y v) m₀ t c)
open Letter.Period.Magnetic.Report (zone)
open Calibration.Parent (Length)
variable (l : Length X₀.F u r δ) {ε : ℝ}
local notation "F₀" => Start.factor B (θ.val-η.val)
local notation "R₀" => (((width m:ℝ)^M)⁻¹)
local notation "Z₀" => Precision.Seed.budget A F₀ (max 1 K)

include hv h₀ ha hk hb in
theorem shared_near (K₃ t₀ : ℝ) (hε : 0 < ε)
    (hy : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v c W N, (Y v).Prefix c W N t) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, SmallAt (Y v) l K₃ t₀ ε t := by
  filter_upwards [hy,radial_arc direction curve hv h₀ ha n,
    Precision.Seed.small A F₀ (max 1 K) (Real.log (q^2)),
    charge_near (P := Z₀) (L := (Calibration.Parent.ceiling X₀.F η r (zone m t₀) K₃ a))
      (K := A₀*K) (R := R₀) l η hp.one hε] with t hp' ht hs he v
  unfold SmallAt
  rw [hk v,hb v]
  exact ⟨hp' v,hs,ht v,he⟩

include hv h₀ ha hk hb hc in
theorem uniform_near (K₃ t₀ : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, SmallAt (Y v) l K₃ t₀ ε t :=
  shared_near direction curve o Y hv h₀ ha hk hb l K₃ t₀ hε
    ((uniform_actual direction curve o Y hv h₀ ha hk hb hc).mono fun _ h v => (h v).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel
end

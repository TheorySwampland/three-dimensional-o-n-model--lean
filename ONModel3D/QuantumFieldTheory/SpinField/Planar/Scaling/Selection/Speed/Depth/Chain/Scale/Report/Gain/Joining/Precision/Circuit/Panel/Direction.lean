module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel.Radius

/-! All finite domains and the unrestricted trajectory have their genuine expansions at one common parameter in every prescribed direction. -/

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

include hv h₀ ha hk hb hc in
theorem uniform_actual :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ v,
      (∀ c W N, (Y v).Prefix c W N t) ∧
        ∀ i : Inputs (o v), Draw.Reading X₀ z g ((o v).path i t) (curve₀ v)
          (q := q) (n := n) t (x₀ v t full (i,none)) (X₀' v t full (i,none)) := by
  filter_upwards [hc,radii direction curve o Y hv h₀ ha hk hb hc] with t ht hr v
  constructor
  · intro i W N
    obtain ⟨hi,hI,hy⟩ := hr v i (stop N) (some W)
    exact (Y v).of_radius i W N (ht v) hi hI hy
  intro i
  have b₀ := (Y v).trajectory (ht v) i
  obtain ⟨hi,hI,hy⟩ := hr v i full none
  let P₀ := (o v).path i t
  refine ⟨fun _ h => b₀.start X₀ z g P₀ hp _ hi hI h,
    ?_,fun l _ _ hS hX => b₀.layer X₀ z g P₀ hp _ l (hy l) hS hX⟩
  rintro (_|l) X hX
  · exact b₀.omit X₀ z g P₀ hp _ hi hX
  exact b₀.absent X₀ z g P₀ hp _ l (hy l) hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel
end

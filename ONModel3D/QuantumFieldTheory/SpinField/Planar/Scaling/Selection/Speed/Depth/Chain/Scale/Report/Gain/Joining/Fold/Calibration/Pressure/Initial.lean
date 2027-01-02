module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Pressure.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Stopped

/-! Use the trimmed entries of the actual stopped panel, including supports meeting the edge of its box. -/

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
    {o : Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1400000

open Acceleration (stop full)
open Turn.Draw.Local (Panel)
open Precision.Seed (Rows Small along)
open Precision.Seed.Bare (Rooted)
open Acceleration.Support (Space)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)

variable (Y : Panel X₀ z g o hp curve M P D) (c : Inputs o)
    {K K₁ K₂ t Λ : ℝ} (I : Rooted X₀.F (r*(1/2+δ)) r H η θ K)
    (J : A → low Q Δ p →L[ℝ] Space X₀.F (r/2) r {0})
    (U W : A → Space X₀.F (r/2) r {0})

local notation "S₀" => Euclidean.source X₀ z g
local notation "L₀" => Precision.Seed.allowance θ (K₁+K₂)
local notation "B₀" => Start.factor o.base.bound (θ.val-η.val)
local notation "Z₀" => Precision.Seed.budget A B₀ (max 1 Y.costBound)
local notation "R₀" => (((width m:ℝ)^M)⁻¹)
local notation "F₀" => I.entries C L₀ S₀ J U W t
local notation "V₀" => (fun N k => Y.vector (stop N) t (c,some (boxes m N k 0)))
open Translation.Reversal
open Translation.Reversal.Direct
open Acceleration.Start.Transfer.RealArc (sample)
open Letter.Period.Magnetic
open Calibration.Parent (Length)
open Precision.Circuit.Exterior (Reading)

variable (Z : Stack.Window (Start.Transfer.RealArc.sample X₀.F X₀.o η curve))
    (l : Length X₀.F u r δ) (W₀ : A → Slot.Mass X₀.F u) (pad : A)
    {N k₀ : ℕ} {B : X₀.F.Tables}
    {Q₀ : Space X₀.F (r*(1/2+δ)) r (boxes m N k₀ 0) →L[ℝ] ℝ}

local notation "V" => boxes m N k₀ 0
local notation "d₀" => trim (labels H V) (seed (F₀ (V₀ N k₀)))

include pad in
theorem initial_denominator (ht : |t| < Y.disk)
    (hv : Stack.Matches X₀.F η (Start.Transfer.RealArc.sample X₀.F X₀.o η curve t)
      (Flow.value X₀.F.cost X₀.F.period_pos B η.width))
    (hq : Reading η B Placement.empty Q₀)
    (hw₀ : ∑ a, W₀ a = Letter.Period.Magnetic.Report.vacuum X₀.F u η)
    (hpref : Y.Prefix c V N t)
    (hi : o.path c t = I.system C L₀ g.geometry.positive.le)
    (hr : Precision.Seed.Rows S₀ (along J) (fun _ => U) (fun _ => W) K₁ K₂ t)
    (hs : Precision.Seed.Small A B₀ (max 1 Y.costBound) (Real.log (q^2)) t) :
    Normalize.total V (Ordinary.charged Y Z c V N) t =
      ↑(Board.read g l η (Finset.empty_subset V)
        (Board.start A X₀.F (r*(1/2+δ)) r η) d₀ W₀ Q₀ (fun _ => 1)) := by
  have hy := initial Y c I J U W hpref hi hr hs
  refine Translation.Reversal.Direct.Ordinary.total_charged Y Z c V N l d₀ W₀ pad ht hv hq hw₀ ?_
  intro X hX
  have hx := (mem_labels.mp hX).2
  rw [trim_at hX,seed_entry _ hx]
  exact (hy.total X hX hx).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel
end

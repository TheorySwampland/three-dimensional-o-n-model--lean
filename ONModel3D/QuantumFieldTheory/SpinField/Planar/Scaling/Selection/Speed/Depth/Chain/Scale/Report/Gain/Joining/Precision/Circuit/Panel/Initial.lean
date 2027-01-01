module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Rooted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Boxed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Layers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Support

/-! Construct the finite positive trajectory from the same clipped branch that defines the trial tilt. -/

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
local notation "X₁" => (fun N k i => Bundle.prepare X₀ r n curve t
  (Y.array (stop N) t (c,some (boxes m N k 0)) i))
local notation "E₀" => (fun N k i => labels H (boxes m N k i))
local notation "M₀" => (fun N k i => boxes m N k (i+1))

theorem initial {N k₀ : ℕ}
    (hpref : Y.Prefix c (boxes m N k₀ 0) N t)
    (hi : o.path c t = I.system C L₀ g.geometry.positive.le)
    (hr : Precision.Seed.Rows S₀ (along J) (fun _ => U) (fun _ => W) K₁ K₂ t)
    (hs : Precision.Seed.Small A B₀ (max 1 Y.costBound) (Real.log (q^2)) t) :
    StartAt g q (Z₀*‖t‖) (E₀ N k₀ 0)
      (Y.array (stop N) t (c,some (boxes m N k₀ 0)) 0) (F₀ (V₀ N k₀)) := by
  have he : o.base.bound = Rooted.ceiling θ K C L₀ := by
    rw [← o.bound c t,hi]
    rfl
  rw [he] at hs ⊢
  refine rooted_start g I S₀ hr hs hpref.solve.1 ?_
  intro X hX hx
  have hu := hpref.initial X hx (mem_labels.mp hX).1
  rw [hi] at hu
  exact hu

theorem rows {N k₀ : ℕ}
    (hpref : Y.Prefix c (boxes m N k₀ 0) N t)
    (hi : o.path c t = I.system C L₀ g.geometry.positive.le)
    (hr : Precision.Seed.Rows S₀ (along J) (fun _ => U) (fun _ => W) K₁ K₂ t)
    (hs : Precision.Seed.Small A B₀ (max 1 Y.costBound) (Real.log (q^2)) t)
    (hΛ : 1 ≤ Λ) (hL : ‖X₀.arc n (curve t)‖ ≤ Λ) :
    FiniteRows g η q (F₀ (V₀ N k₀)) (X₁ N k₀) (E₀ N k₀) (M₀ N k₀) N Λ (Z₀*‖t‖) := by
  have hy := Y.supported hpref.control (boxes m N k₀) (N := N)
    (fun _ hj => child_mem_iff hj) c
  exact boxed_rows g (X₀.arc n (curve t)) _ _ hΛ hL (initial Y c I J U W hpref hi hr hs)
    (hpref.restricted _ hy.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel
end

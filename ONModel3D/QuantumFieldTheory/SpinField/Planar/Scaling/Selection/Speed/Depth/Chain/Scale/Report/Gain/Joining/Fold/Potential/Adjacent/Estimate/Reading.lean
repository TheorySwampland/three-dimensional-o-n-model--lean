module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Realization

/-! Identify both sampled covariances on the restricted physical panel, including their exact common factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale depth)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slice slot after)
open Actual.Overlap (Setting)
open Actual.Overlap.Neighbor (Position)
open Real (exp)
open scoped Classical Topology

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

open WordJet PowerSeries
open Actual.Ancestor
open Actual.Reverse (Test)
open Actual.Overlap

variable [FiniteDimensional ℝ X] {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {n k : ℕ} {x : ℕ → X} {ξ : X} {a u b : ℕ}

open Actual.Overlap.Neighbor (index panel turn reset)
open Actual.Overlap (Pushed)
open Actual.Ancestor.Shift.Scale (Rapid radius)
open Residual (on_slice scale_slice time_limit)
open Actual.Reverse (Cost)
open Actual.Update (average)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)

local notation "q₁" => index Z j
local notation "q₂" => index Z (Neighbor.next j)
local notation "S₀" => panel S j
local notation "π₁" => (fun s => min_le_left (S (j s)) (S (Neighbor.next j s)))
local notation "π₂" => (fun s => min_le_right (S (j s)) (S (Neighbor.next j s)))
local notation "σ₀" => scan p j x y n
local notation "G₁" => left p j x y n
local notation "G₂" => right p j x y n
local notation "L₀" => law p j

variable {α : ℕ → ℝ} {K : ℕ}

open Evaluation (covariance field reading rawRow firstSample secondSample velocity)
open Actual.Reverse (lift)
open Center (observe)
open Exact (Local)
open Actual.Update (Layers)

local notation "u₁" => first p d j x y n
local notation "u₂" => second p d j x y n
local notation "ξ₀" => coefficient p j x
local notation "Z₀" => (fun s => q₂ (s,0))

def observedAt {s u a : ℕ} (U : Reverse.Row A s)
    {q : Letters A} (hp : ∀ L x, 0 < entries q L x) (Y : Layers A)
    (h : a ≤ s) (hu : u ≤ a) (f : Test A a) :=
  covariance (average hp s+U) h f (lift hu (observe hp u (summed q Y)))

omit [FiniteDimensional ℝ X] in
theorem left_row (j : ℕ → ℕ) (x : ℕ → X) (y : ℕ → ℝ) (n s : ℕ) :
    left p j x y n s =
      (∑ i : Fin n, p.F (j s) (y s^16 • x s) i.val (p.R (j s)+1)).comp
        (Reverse.lift (min_le_left (S (j s)) (S (Neighbor.next j s)))) := by
  rw [left,Neighbor.first_exact p.series,Neighbor.firstRow,Polynomial.Series.identify p.series,
    Fin.sum_univ_eq_sum_range (fun i => p.F (j s) (y s^16 • x s) i (p.R (j s)+1))]
  rfl

theorem right_row (hj' : Tendsto (Neighbor.next j) l g) (hy : PositiveScale l y)
    (hn : 0 < n) :
    ∀ᶠ s in l, G₂ s =
      (∑ i : Fin n, p.F (Neighbor.next j s) (σ₀ s) i.val (p.R (Neighbor.next j s))).comp
        (Reverse.lift (π₂ s)) := by
  filter_upwards [Neighbor.second_exact p.series σ₀ hy hj' hn] with s he
  rw [right,he.1,Neighbor.secondRow,Fin.sum_univ_eq_sum_range
    (fun i => p.F (Neighbor.next j s) (σ₀ s) i (p.R (Neighbor.next j s)))]
  rfl

omit [FiniteDimensional ℝ X] in
theorem left_law (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ)) :
    ∀ᶠ s in l, p.q (j s) (p.R (j s)+1) = Z₀ s := by
  filter_upwards [center hy (index_left p hj hy hr one_pos)] with s hs
  rw [Perturb.state,show slot p.R j (after (s,0)) = p.R (j s)+1 by simp [slot,after]] at hs
  exact hs

omit [FiniteDimensional ℝ X] in
theorem right_law (hj' : Tendsto (Neighbor.next j) l g) (hy : PositiveScale l y)
    (hr' : window y =o[l] fun s => (p.R (Neighbor.next j s):ℝ)) :
    ∀ᶠ s in l, p.q (Neighbor.next j s) (p.R (Neighbor.next j s)) = Z₀ s := by
  filter_upwards [center hy (index_right p hj' hy hr' one_pos)] with s hs
  simpa [Perturb.state,slot] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate
end

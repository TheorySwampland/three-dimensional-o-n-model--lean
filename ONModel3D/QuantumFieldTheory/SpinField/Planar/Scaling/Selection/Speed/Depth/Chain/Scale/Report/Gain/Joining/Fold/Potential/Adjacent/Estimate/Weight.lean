module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Reading
import Mathlib.Tactic.Positivity

/-! Realize every sample of the two formal expressions by the posterior of its actual physical field. -/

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

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem left_read (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (n : ℕ) (i : I) :
    ∀ᶠ s in l, ∀ {a u : ℕ} (h : a ≤ S₀ s) (hu : u ≤ a) (f : Test A a),
      observedAt (left p j x y n s) (L₀ s) (first p d j x y n i (s,0)) h hu f =
        y s^8 * firstSample p d n (j s) (h.trans (π₁ s)) hu f i (x s) (y s^16) := by
  filter_upwards [left_law p hj hy hr,first_sum p d hj hy hx n] with s he hs a u h hu f
  unfold observedAt
  rw [left_row]
  exact realize (positive (p.lower _ _) hκ) (L₀ s) he _
    (field (d.V i) (j s) (p.R (j s)+1) n (y s^16 • x s)) _ (hs i) (π₁ s) h hu f

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
theorem right_read (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g)
    (hy : PositiveScale l y) (hr' : window y =o[l] fun s => (p.R (Neighbor.next j s):ℝ))
    (hpush : Pushed l y j v.interior p.R p.F) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (hn : 0 < n)
    (i : I) (hV : ∀ b, Local l y q₂ 7 (u₂ b)) :
    ∀ᶠ s in l, ∀ {a u : ℕ} (h : a ≤ S₀ s) (hu : u ≤ a) (f : Test A a),
      observedAt (G₂ s) (L₀ s) (blend (ξ₀ (B i) y n B) u₂ (s,0)) h hu f =
        y s^8 * secondSample p d n (j s) (h.trans (π₂ s)) hu f i (x s) (y s^16) := by
  filter_upwards [right_law p hj' hy hr',second_sum p d hj hj' hy hpush hx n,
    right_row (x := x) p hj' hy hn,center hy (blend_sum hV one_pos (ξ₀ (B i) y n B)),
    hy.pos] with s he hs hG hv hp a u h hu f
  unfold observedAt
  rw [hG,hv]
  refine (combine (positive (p.lower _ _) hκ) (L₀ s) he _
    (fun b => field (d.V b) (Neighbor.next j s) (p.R (Neighbor.next j s)) n (σ₀ s))
    (fun b => u₂ b (s,0)) hs (π₂ s) h hu f _).trans ?_
  simp only [coefficient,Evaluation.tangent_eq p j x (B i) n s hp]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate
end

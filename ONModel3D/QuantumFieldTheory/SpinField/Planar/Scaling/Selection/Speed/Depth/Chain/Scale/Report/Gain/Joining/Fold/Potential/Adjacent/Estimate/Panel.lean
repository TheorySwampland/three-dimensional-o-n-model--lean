module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Panel

/-! Keep the common letter and both physical rows at exactly the shifted observation time. -/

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
    {n k : ℕ} {x : ℕ → X} {ξ : X} {a u b : ℕ}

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


theorem center {P : Time → Prop} (hy : PositiveScale l y)
    (h : ∀ᶠ s in slice l y 1, P s) :
    ∀ᶠ s in l, P (s,0) := by
  filter_upwards [on_slice.mp h,hy.large] with s hs hi
  exact hs 0 (by simpa only [Int.natAbs_zero,Nat.cast_zero,one_mul] using zero_le_one.trans hi)

def left (j : ℕ → ℕ) (x : ℕ → X) (y : ℕ → ℝ) (n s : ℕ) : Reverse.Row A (panel S j s) :=
  (Placement.row p.F p.R j y (turn y x) n (after (s,0))).comp
    (Reverse.lift (min_le_left (S (j s)) (S (Neighbor.next j s))))

def right (j : ℕ → ℕ) (x : ℕ → X) (y : ℕ → ℝ) (n s : ℕ) : Reverse.Row A (panel S j s) :=
  (Placement.row p.F p.R (Neighbor.next j) y (reset y (scan p j x y n)) n (s,0)).comp
    (Reverse.lift (min_le_right (S (j s)) (S (Neighbor.next j s))))

include p in
omit [FiniteDimensional ℝ X] in
theorem law (j : ℕ → ℕ) (s : ℕ) :
    ∀ L u, 0 < entries (index Z (Neighbor.next j) (s,0)) L u :=
  positive (p.hz _) hκ

omit [FiniteDimensional ℝ X] in
theorem left_price (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (n : ℕ) :
    ∃ k ≥ 2, ∃ a : ℕ, ∀ᶠ s in l, Cost (q₂ (s,0)) k a (y s^7) (left p j x y n s) := by
  have h := Neighbor.position p.geometry hj hy hr (Neighbor.turn_small hy hx)
  obtain ⟨k,hk,hb⟩ := Neighbor.small h p.series n
  obtain ⟨a,ha⟩ := (hb 1 one_pos).row
  refine ⟨k,hk,?_⟩
  refine ⟨a,(center hy ha).mono fun s hs => ?_⟩
  rw [← Neighbor.index_step]
  exact Overlap.restricted hs (π₁ s)

theorem paired_price [l.NeBot] (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (j s):ℝ))
    (hr' : window y =o[l] fun s => (p.R (Neighbor.next j s):ℝ))
    (hpush : Pushed l y j v.interior p.R p.F) (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1)
    (hk : 4 ≤ k) (hn : k+4 ≤ n) :
    ∃ M ≥ 2, ∃ a : ℕ, ∀ᶠ s in l, Cost (q₂ (s,0)) M a (y s^k)
      (left p j x y n s - right p j x y n s) := by
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  obtain ⟨M,hM,h⟩ := ordinary p hj hj' hy hr hr' hpush hx hk hn
  obtain ⟨a,ha⟩ := (h 1 one_pos).1
  exact ⟨M,hM,a,center hy ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate
end

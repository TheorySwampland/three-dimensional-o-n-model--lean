module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Pair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Compute each original layer sum at the two actual physical positions with its exact common factor. -/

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

open Evaluation (field)

theorem read_sum (n : ℕ) :
    ∀ᶠ s in g, ∀ b : I, ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*p.R s, ∀ t : ℝ,
      summed (p.q s i) (Polynomial.field hκ (p.lower s) (d.V b s x) n t i) =
        t • field (d.V b) s i n (t • x) := by
  have h₀ := eventually_all.mpr fun b : I => eventually_all.mpr fun j : Fin n =>
    Perturb.field_converges (d.solved b) j.val
  filter_upwards [h₀] with s hs b x hx i hi t
  have ht := Actual.Polynomial.Converges.sum (fun j : Fin n => hs b j x hx i hi)
    (fun j => t^(j.val+1))
  refine ht.trans ?_
  rw [field,Evaluation.marked,smul_sum]
  refine sum_congr rfl fun j _ => ?_
  let r := Classical.choice (Word.Arm.sampling X j.val)
  have h := Perturb.Pick.form r ((d.solved b).graded s j.val i).1
  rw [h.scale,smul_smul,← pow_succ']

theorem first_sum (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (n : ℕ) :
    ∀ᶠ s in l, ∀ i : I,
      summed (p.q (j s) (p.R (j s)+1)) (first p d j x y n i (s,0)) =
        y s^8 • field (d.V i) (j s) (p.R (j s)+1) n (y s^16 • x s) := by
  filter_upwards [hj.eventually (read_sum p d n),Neighbor.turn_small hy hx,
    (p.geometry.hr.comp hj).eventually (eventually_ge_atTop 1)] with s hs hx hR i
  have hi : p.R (j s)+1 ≤ 2*p.R (j s) := by change 1 ≤ p.R (j s) at hR; omega
  rw [first,Function.comp_apply,Placement.field,show slot p.R j (after (s,0)) = p.R (j s)+1 by
    simp [slot,after]]
  have he := hs i _ hx _ hi (y s^8)
  rw [turn,smul_smul,← pow_add] at he
  exact he

theorem second_sum (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g)
    (hy : PositiveScale l y) (hpush : Pushed l y j v.interior p.R p.F)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (n : ℕ) :
    ∀ᶠ s in l, ∀ b : I, summed (p.q (Neighbor.next j s) (p.R (Neighbor.next j s)))
      (second p d j x y n b (s,0)) =
        y s^8 • field (d.V b) (Neighbor.next j s) (p.R (Neighbor.next j s)) n (scan p j x y n s) := by
  filter_upwards [hj'.eventually (read_sum p d n),scan_unit p hj hy hpush hx n,hy.pos]
    with s hs hx hp b
  rw [second,Placement.field,show slot p.R (Neighbor.next j) (s,0) = p.R (Neighbor.next j s) by
    simp [slot]]
  have he := hs b _ hx (p.R (Neighbor.next j s)) (by omega) (y s^8)
  rw [reset,smul_inv_smul₀ (pow_pos hp _).ne'] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.GraphCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Exterior
import Mathlib.Tactic.Linarith

/-! Put back the physical weight on each mark, keeping the upper total variation and the bounded density estimates separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)
open Meet.Weight (actual)

variable {s : Shape} {B : ℕ} {R : Spacing} {A : ℝ}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (Network.Eliminate.low Q Δ d)] {e : OrthonormalBasis κ ℝ (Network.Eliminate.low Q Δ d)}
    {F : ∀ i, κ → Network.Eliminate.Wall.Test i} {G : ℕ → κ → Outer}
    {S : LatticeFamily} {p : RealTest} {U : Set (FieldLaw 2)}
    {s₀ ℓ β b M C q : ℝ} {H : ℝ → ℝ} {w J : ℕ → ℝ}

open QFTInfra.Foundation (Point)
open Eliminate.Wall (channel)
open scoped Ring
open Recovery.Strong.Magnetic (info local_lattice)
open Zoom (views project bounded_project)
variable {O : Set (Point 2)} {z : Spacing → Spacing}
    {hν : IsFreeBoundaryState betaChi ν} {D K L T : ℝ} {x : Data s}
    {i : Option (Chain s)} {h : Fits R T A B x}

open Acceleration.Support (Fiber)
open Zoom (response)
variable {Φ : Flow.Frame κ} {u r : ℝ} {X : Finset Site} {m : Flow.Family → ℝ}

namespace Stage
variable (a : Stage hν e F G Φ R B m)

open Zoom (Watches CylinderBound signedMass bareCost)
open Frontier.Letter.Pairing (complexity)
variable {μ : FieldLaw 2} {c α : ℝ}

structure Priced (a : Stage hν e F G Φ R B m) (α c : ℝ) : Prop where
  positive : 0 < α
  exponent : 0 ≤ c
  leg : a.K ≤ Real.exp c
  wall : α * expense κ a.L ≤ Real.exp c
  scale : 0 ≤ a.q
  entry : 0 ≤ a.D
  paid : a.D ≤ Φ.cost
  marked : α * a.q ≤ Flow.markPrice Φ.ratio.val

variable {a}

theorem Priced.low (h : a.Priced α c) (w : Flow.Family) :
    α ^ Flow.count w.2 * a.coarse w ≤ Real.exp (c * complexity w) := by
  rw [coarse,mul_left_comm,← mul_pow]
  have hp := mul_nonneg h.positive.le (zero_le_one.trans (expense_ge κ a.L))
  refine (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans a.enough) h.leg w.1)
    (pow_le_pow_left₀ hp h.wall (Flow.count w.2)) (pow_nonneg hp _)
    (pow_nonneg (Real.exp_pos _).le _)).trans ?_
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp,complexity]
  linarith only [h.exponent]

theorem Priced.high (h : a.Priced α c) (w : Flow.Family) :
    α ^ Flow.count w.2 * a.fine w ≤ bareCost Φ w := by
  rw [fine,bareCost,mul_left_comm,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ h.entry h.paid _)
    (pow_le_pow_left₀ (mul_nonneg h.positive.le h.scale) h.marked _)
    (pow_nonneg (mul_nonneg h.positive.le h.scale) _) (pow_nonneg Φ.cost_pos.le _)

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Product

/-! Sum the product bound before restoring the two choices
of signs. Its constants depend on the number of slots only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight

open Finset

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length.Return (Active)
open Matching (charge)
open NonGaussian (twoPoint)
open NonGaussian.Dipole (corr corr_inv)
variable {ν : Collision.State} {z D C B : ℝ} {P Q : XY.Charge Site}
    {S T : Set Site} {n m : ℕ}

variable {I J E F : Type} [Fintype I] [Fintype J] [Fintype E] [Fintype F]

namespace Layout
variable {X : Layout I E} {Y : Layout J F}

def piece (ν : Collision.State) (X : Layout I E) (Y : Layout J F) (s : Bool) (i : E) :=
  ∑ a, ∑ b, term ν X Y s i a b

def total (ν : Collision.State) (X : Layout I E) (Y : Layout J F) (s : Bool) :=
  ∑ i, piece ν X Y s i

omit [Fintype E] in
theorem piece_bound (hν : Active ν) (hz : 0 ≤ z)
    (hX : X.Ready ν z D 1) (hY : Y.Ready ν z D 2)
    (hf : Apart ν z D X.domain Y.domain)
    (s : Bool) (i j : E) :
    expectation ν (piece ν X Y s i * piece ν X Y s j) ≤
      index I J D * (X.cost i * X.cost j * X.single i j) * Y.squareCost s := by
  simp only [piece,squareCost,sum_mul]
  simp only [mul_sum,map_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ =>
    sum_le_sum fun d _ => ?_
  exact product hν hz hX hY hf s i j a b c d

theorem total_bound (hν : Active ν) (hz : 0 ≤ z)
    (hX : X.Ready ν z D 1) (hY : Y.Ready ν z D 2)
    (hf : Apart ν z D X.domain Y.domain) (s : Bool) :
    expectation ν (total ν X Y s ^ 2) ≤
      index I J D * X.pairCost * Y.squareCost s := by
  rw [sq]
  simp only [total,pairCost,Finset.sum_mul]
  simp only [Finset.mul_sum,Finset.sum_mul,map_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => piece_bound hν hz hX hY hf s i j

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Encoding

/-! A finite family of labelled words. Zero coefficients
need no support assumption. This allows one common finite lattice box
for every slot while retaining the separate supports of the weights. -/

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

structure Layout (I E : Type) where
  q : I → Bool
  x : E → I → Site
  weight : E → ℝ
  cost : E → ℝ
  region : I → Set Site
  edge : I → Site → Site → ℝ

namespace Layout

variable (X : Layout I E)

def word (i : E) := charge X.q (X.x i)

def table := toTable X.word X.weight

def domain := ⋃ i, X.region i

structure Ready (ν : Collision.State) (z D : ℝ) (n : ℕ) : Prop where
  slots : Region ν z D X.region X.edge
  inside : ∀ i, X.weight i ≠ 0 → In X.region (X.x i)
  positive : ∀ i, 0 ≤ X.weight i
  nonneg : ∀ i, 0 ≤ X.cost i
  bound : ∀ i, X.weight i ≤ z^(Fintype.card I*n) * X.cost i

def single (i j : E) := short X.edge (X.x i) (X.x j) true

def unit (i j : E) (s : Bool) :=
  X.cost i * X.cost j * short X.edge (X.x i) (X.x j) (!s)

def twice (i j k l : E) (s : Bool) :=
  square X.edge (X.x i) (X.x j) (X.x k) (X.x l) s

def pairCost := ∑ i, ∑ j, X.cost i * X.cost j * X.single i j

def squareCost (s : Bool) :=
  ∑ i, ∑ j, ∑ k, ∑ l, X.unit i j s * X.unit k l s * X.twice i j k l s

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight
end

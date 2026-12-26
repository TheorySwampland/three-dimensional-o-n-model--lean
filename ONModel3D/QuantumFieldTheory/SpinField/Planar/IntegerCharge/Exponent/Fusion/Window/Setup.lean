module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Window.Moment

/-! A finite positive average of pairs at the sampling mesh. The two
legs of a window are chosen independently. The terminal Gram form
allows arbitrary finite linear combinations of such windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Critical Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Estimate (Pair green)
open Gram (physical g f b)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

abbrev Slot := Site × Site
abbrev Tests := Fin 2 → RealTest

def point (k : ℕ) : Site → Point 2 := latticePoint (Sample.step k).val
def place (k : ℕ) (a : Slot) : Pair := (point k a.1, point k a.2)

structure Plan where
  nodes : Finset Slot
  w : Slot → ℝ
  nonneg : ∀ a ∈ nodes, 0 ≤ w a
  mass : ∑ a ∈ nodes, w a = 1

def Plan.Inside (W : Plan) (k : ℕ) (E : Set Pair) :=
  ∀ a ∈ W.nodes, W.w a ≠ 0 → place k a ∈ E

def avg (k : ℕ) (W V : Plan) (A : Pair → Pair → ℝ) :=
  ∑ i ∈ W.nodes, ∑ j ∈ V.nodes, W.w i * V.w j * A (place k i) (place k j)

def Slice (k : ℕ) (Y : Tests) (M : Finset Site) :=
  ∀ l x, x ∉ M → Sample.weights k Y l x = 0

def total (k : ℕ) (Y : Tests) :=
  gridMass (Sample.step k) (Y 0) * gridMass (Sample.step k) (Y 1)

def coeff (k : ℕ) (Y : Tests) (a : Slot) :=
  Sample.weights k Y 0 a.1 * Sample.weights k Y 1 a.2

def Samples (k : ℕ) (Y : Tests) (W : Plan) :=
  ∃ M : Finset Site, Slice k Y M ∧ W.nodes = M ×ˢ M ∧
    W.w = fun i => coeff k Y i / total k Y

def region (Y : Tests) : Set Pair := tsupport ⇑(Y 0) ×ˢ tsupport ⇑(Y 1)
def Good (Y : Tests) := ∀ i, IsProbabilityTest (Y i)

def shrink (Y : Tests) (s : Spacing) := localize Y 0 s

def form (ν : State) (z : UnitFn) (k : ℕ) (P Q : Pair) (W V : Plan) :=
  avg k W V (Gram.entry (Gram.read ν z k) P Q)

def energy (ν : State) (z : UnitFn) (k : ℕ) (W : Plan) :=
  avg k W W (f (Gram.read ν z k))

def cost (μ : FieldLaw 2) (Y : Tests) := |(fourPoint μ Y Y).re| + 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
end

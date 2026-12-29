module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! A finite XY graph has an edge list, with either orientation allowed for each edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Twist (graphWeight continuous_graphWeight)
open NonGaussian (betaChi)

structure Network (V E : Type) where
  start : E → V
  stop : E → V

namespace Network

variable {V E : Type} (G : Network V E)

def coupling [DecidableEq E] (A : Finset E) (e : E) : ℝ :=
  if e ∈ A then betaChi else 0

variable [Fintype V] [Fintype E] [DecidableEq E]

def weight (A : Finset E) : (V → Circle) → ℝ :=
  graphWeight G.start G.stop (coupling A)

def partition (A : Finset E) : ℝ :=
  ∫ z, G.weight A z ∂XY.product V

def value (A : Finset E) : ℝ :=
  Real.log (G.partition A)

omit [Fintype V] in
theorem continuous_weight (A : Finset E) : Continuous (G.weight A) :=
  continuous_graphWeight _ _ _

theorem partition_pos (A : Finset E) : 0 < G.partition A := by
  have h : Integrable (G.weight A) (XY.product V) :=
    (G.continuous_weight A).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact integral_exp_pos h

theorem partition_empty : G.partition ∅ = 1 := by
  simp [partition, weight, graphWeight, coupling]

omit [Fintype V] in
theorem weight_sum (A : Finset E) (z : V → Circle) :
    G.weight A z = Real.exp (∑ e ∈ A, betaChi * XY.re (z (G.start e) / z (G.stop e))) := by
  unfold weight graphWeight
  congr 1
  simp only [coupling, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

end Network
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Twist (graphWeight continuous_graphWeight)
open NonGaussian (betaChi)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

/-- The endpoint of a positively oriented bond in the finite periodic lattice. -/
def tip (p : Site →+ T) (e : T × Fin 3) : T := e.1 + p (Pi.single e.2 1)

/-- Keep precisely the bonds whose starting sites belong to the selected region. -/
def bond (A : Finset T) (e : T × Fin 3) : ℝ := if e.1 ∈ A then betaChi else 0

/-- The XY partition function of a selected bond region on the torus. -/
def partition (p : Site →+ T) (A : Finset T) : ℝ :=
  ∫ z, graphWeight Prod.fst (tip p) (bond A) z ∂XY.product T

theorem partition_empty (p : Site →+ T) : partition p ∅ = 1 := by
  simp [partition,graphWeight,bond]

theorem partition_pos (p : Site →+ T) (A : Finset T) : 0 < partition p A := by
  have hc := continuous_graphWeight Prod.fst (tip p) (bond A)
  have h : Integrable (graphWeight Prod.fst (tip p) (bond A)) (XY.product T) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact integral_exp_pos h

open scoped InnerProductSpace in
theorem partition_full (p : Site →+ T) :
    partition p Finset.univ = torusPartition 2 betaChi p := by
  unfold partition torusPartition
  rw [← (XY.points_preserving T).integral_comp (XY.points T).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with η
  have hp (i : T) : XY.points T η i = XY.point (η i) := rfl
  simp only [graphWeight,torusWeight,torusEnergy,bond,Finset.mem_univ,ite_true,
    Fintype.sum_prod_type,tip,hp,← XY.inner_eq,Finset.mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Readout

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer

open Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Plane (clock inclusion placement read read_inner vacuumPhysical)
open scoped ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Index) ≤ mesh U)
    (ht : Tendsto t U atTop) {ι : Type} [DecidableEq ι] (Y Z : ι → Region)

theorem read_empty : read hν hv ht (joint Y Z ∅) = 1 := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [read_inner,Ultra.operator_one V (.of_forall (joint_empty Y Z))]
  rfl

theorem joint_singleton (j : ι) : joint Y Z {j} = localOp Y Z j := by
  apply Subtype.ext
  funext p
  have h := joint_insert Y Z (notMem_empty j) p
  rw [joint_empty,mul_one] at h
  exact h

/-- Only the vacuum and one real magnetic vector occur as right
endpoints of equal-time products. -/
def column (j : ι) (S : Finset ι) (y : Light.Plane.physical hν hv ht) : Prop :=
  ∀ x : Light.Plane.physical hν hv ht,
    ⟪x,read hν hv ht (joint Y Z (insert j S)) y⟫ =
      ⟪x,read hν hv ht (localOp Y Z j) (read hν hv ht (joint Y Z S) y)⟫

theorem column_empty (j : ι) (y : Light.Plane.physical hν hv ht) :
    column hν hv ht Y Z j ∅ y := by
  intro x
  rw [show insert j (∅ : Finset ι) = {j} from rfl,joint_singleton,read_empty]
  rfl

theorem column_of_matrix (j : ι) (S : Finset ι) (y : Light.Plane.physical hν hv ht)
    (hf : Light.Plane.Framed V t (patch (holes Y S) (holes Z S)))
    (hon : Wave.On V (patch (holes Y S) (holes Z S)) (joint Y Z S))
    (hm : ∀ x : Light.Plane.physical hν hv ht,
      ⟪x.val,(clock hν t).compress V (joint Y Z (insert j S)) y.val⟫ =
        ⟪x.val,(clock hν t).compress V (localOp Y Z j)
          ((clock hν t).compress V (joint Y Z S) y.val)⟫) :
    column hν hv ht Y Z j S y := by
  intro x
  rw [Light.Plane.read,Light.Plane.read,Recover.pullback_inner,Recover.pullback_inner,
    ← Light.Plane.read_apply hν hv ht hf hon]
  exact hm x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer
end

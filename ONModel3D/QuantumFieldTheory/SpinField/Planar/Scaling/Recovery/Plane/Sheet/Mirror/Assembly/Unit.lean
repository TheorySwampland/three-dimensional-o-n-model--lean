module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Matrix.Action

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Assembly

open Filter MeasureTheory Set
open StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (level lower upper mirror reindex)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge
open Scaling.Equator.Loop.Time
open scoped ComplexConjugate ComplexInnerProductSpace

open Time (Bounded readLp readLp_ae project bounded_memLp)
open Light.Plane (Whole)

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

open Time (Inserts)
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] {hν : IsFreeBoundaryState betaChi ν}

open MatrixAction (action action_bound action_limit)
attribute [local irreducible] MatrixAction.action

variable (hν : IsFreeBoundaryState betaChi ν)

set_option maxHeartbeats 1000000 in
def unitBlock {x y : Row s} (B : Gate x y) :
    Time.Block hν (action hν (Matrix.single x y 1)) where
  value := Block.value B
  measurable := Support.value_time B
  bounded := Block.value_bound B
  inserts := Block.inserts B hν (action_limit hν (Matrix.single x y 1))

def expansionOp (M : Matrix (Row s) (Row s) ℂ) (e : I ≃ Entry s) :
    Whole ν →L[ℂ] Whole ν :=
  ∑ i : I, M (e i).1 (e i).2 • action hν (Matrix.single (e i).1 (e i).2 1)

theorem expansionOp_eq (M : Matrix (Row s) (Row s) ℂ) (e : I ≃ Entry s) :
    expansionOp hν M e = ∑ x, ∑ y, M x y • action hν (Matrix.single x y 1) := by
  unfold expansionOp
  rw [e.sum_comp (fun p : Entry s => M p.1 p.2 • action hν (Matrix.single p.1 p.2 1)),
    Fintype.sum_prod_type]

def packet (M : Matrix (Row s) (Row s) ℂ) (e : I ≃ Entry s)
    (G : ∀ i, Gate (e i).1 (e i).2) : Time.Block hν (expansionOp hν M e) :=
  sumBlock (fun i => M (e i).1 (e i).2) (fun i => unitBlock hν (G i))

theorem packet_value (M : Matrix (Row s) (Row s) ℂ) (e : I ≃ Entry s)
    (G : ∀ i, Gate (e i).1 (e i).2) :
    (packet hν M e G).value = expansion M e G := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Assembly
end

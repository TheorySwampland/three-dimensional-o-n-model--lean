module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Tested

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

open MatrixAction (action_sum action_join)
open Support (separated_lower separated_upper norm_conjugateMatrix)

variable (hν : IsFreeBoundaryState betaChi ν) (M : Matrix (Row s) (Row s) ℂ)

def matrixBlock (e : I ≃ Entry s) (G : ∀ i, Gate (e i).1 (e i).2) :
    Time.Block hν (action hν M) where
  value := expansion M e G
  measurable := (packet hν M e G).measurable
  bounded := (packet hν M e G).bounded
  inserts := by
    rw [action_sum hν M,← expansionOp_eq hν M e]
    exact (packet hν M e G).inserts

def ordinary : Time.Block hν (action hν M) :=
  matrixBlock hν M (Equiv.refl (Entry s)) (fun p => gate p.1 p.2)

variable {j : Fin 3} {m : ℤ}

theorem reflected_bound (hM : ‖M‖ ≤ 1)
    (hs : Disjoint (neighborhood (area s)) (area (Support.flip j m s))) :
    ‖action hν (pairMatrix hs M)‖ ≤ 1 := by
  rw [pairMatrix,action_join]
  let N := Support.conjugateMatrix (Support.reflected j m s) M
  have hn : ‖action hν N‖ ≤ 1 := (action_bound hν N).trans
    ((norm_conjugateMatrix _ M).trans_le hM)
  calc
    _ ≤ ‖action hν M‖ * ‖action hν N‖ := norm_mul_le (action hν M) (action hν N)
    _ ≤ ‖action hν N‖ := mul_le_of_le_one_left (norm_nonneg (action hν N))
      ((action_bound hν M).trans hM)
    _ ≤ 1 := hn

/-- A genuine angular contraction with room for one spatial lattice
step admits a reflected spin block of norm at most one. -/
def tested (hM : ‖M‖ ≤ 1) (b : Bool) (hj : j ≠ 0) (m : ℤ)
    (h : ∀ u ∈ area s, if b then m+1 ≤ u j else u j ≤ m-1) :
    Time.Tested hν b j m (action hν M) where
  toBlock := ordinary hν M
  side := kernel_side M b j m h
  reflected := by
    have hs : Disjoint (neighborhood (area s)) (area (Support.flip j m s)) := by
      cases b
      · exact separated_lower hj m s h
      exact separated_upper hj m s h
    exact ⟨_,reflected_bound hν M hM hs,
      matrixBlock hν _ (pairIndex hs) (pairGate hs hj),expansion_square hs hj M⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Assembly
end

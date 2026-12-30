module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Support.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly.Pair
import Mathlib.Tactic.Ring

/-! Expanding a finite matrix into spin gates produces a local kernel.
Its reflected square expands by the product of the two matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Assembly

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open Equator.Plane (Bit block mem_block place)
open Equator.Plane.Bridge (Row area)
open Recovery.Plane.Sheet.Mirror (Gate gate reflection half)
open Recovery.Plane.Sheet.Mirror.Time (Bounded readLp readLp_ae project bounded_memLp)
open Recovery.Plane.Sheet.Mirror.Assembly (Entry pairIndex pairGate pairMatrix pair_entry)
open Recovery.Plane.Sheet.Mirror.Support (separated_lower separated_upper norm_conjugateMatrix
  reflected reflectGate conjugateMatrix)
open UniqueCFT.Entropy
open Time (Inserts)
open scoped Matrix.Norms.L2Operator

variable {s : Finset Bit}

variable (β : Band)

def expansion {I : Type} [Fintype I] (M : Matrix (Row s) (Row s) ℂ)
    (e : I ≃ Entry s) (G : ∀ i, Gate (e i).1 (e i).2) (σ : Config) : ℂ :=
  ∑ i, M (e i).1 (e i).2 * Block.value β (G i) σ

def kernel (M : Matrix (Row s) (Row s) ℂ) : Config → ℂ :=
  expansion β M (Equiv.refl (Entry s)) (fun p => gate p.1 p.2)

theorem kernel_side (M : Matrix (Row s) (Row s) ℂ) (b : Bool) (j : Fin 3) (m : ℤ)
    (h : ∀ u ∈ area s, if b then m+1 ≤ u j else u j ≤ m-1) :
    Measurable[observed 2 (half b j m)] (kernel β M) :=
  Finset.measurable_sum _ fun p _ => (Support.value_side β (gate p.1 p.2) b j m h).const_mul _

variable {j : Fin 3} {m : ℤ}
  (hs : Disjoint (neighborhood (area s)) (area (Recovery.Plane.Sheet.Mirror.Support.flip j m s)))

theorem pair_value (hj : j ≠ 0) (p q : Entry s) (σ : Config) :
    Block.value β (pairGate hs hj (p,q)) σ = Block.value β (gate p.1 p.2) σ *
      conj (Block.value β (gate q.1 q.2) (reflection j m σ)) := by
  exact (Support.value_joinGate β hs (gate p.1 p.2) (reflectGate hj m (gate q.1 q.2)) σ).trans
    (congrArg (Block.value β (gate p.1 p.2) σ * ·) (Support.value_reflectGate β hj m (gate q.1 q.2) σ))

theorem expansion_square (hj : j ≠ 0) (M : Matrix (Row s) (Row s) ℂ) (σ : Config) :
    expansion β (pairMatrix hs M) (pairIndex hs) (pairGate hs hj) σ =
      kernel β M σ * conj (kernel β M (reflection j m σ)) := by
  rw [expansion,Fintype.sum_prod_type]
  unfold kernel expansion
  rw [map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pair_entry,pair_value,map_mul]
  exact mul_mul_mul_comm _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Assembly
end

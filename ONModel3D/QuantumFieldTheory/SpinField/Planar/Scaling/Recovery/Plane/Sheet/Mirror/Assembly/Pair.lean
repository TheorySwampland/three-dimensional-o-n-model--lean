module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support.Conjugate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Matrix.Join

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

open Support
open UniqueCFT.Entropy (split)
open scoped Matrix.Norms.L2Operator

abbrev Entry (s : Finset Bit) := Row s × Row s

def expansion {I : Type} [Fintype I] (M : Matrix (Row s) (Row s) ℂ)
    (e : I ≃ Entry s) (G : ∀ i, Gate (e i).1 (e i).2) (σ : Config) : ℂ :=
  ∑ i, M (e i).1 (e i).2 * Block.value (G i) σ

def kernel (M : Matrix (Row s) (Row s) ℂ) : Config → ℂ :=
  expansion M (Equiv.refl (Entry s)) (fun p => gate p.1 p.2)

theorem kernel_side (M : Matrix (Row s) (Row s) ℂ) (b : Bool) (j : Fin 3) (m : ℤ)
    (h : ∀ u ∈ area s, if b then m+1 ≤ u j else u j ≤ m-1) :
    Measurable[observed 2 (half b j m)] (kernel M) :=
  Finset.measurable_sum _ fun p _ => (value_side (gate p.1 p.2) b j m h).const_mul _

variable {j : Fin 3} {m : ℤ}
  (hs : Disjoint (neighborhood (area s)) (area (Support.flip j m s)))

def pairIndex : Entry s × Entry s ≃ Entry (s ∪ Support.flip j m s) :=
  let f := (Equiv.prodCongr (Equiv.refl (Row s)) (reflected j m s)).trans
    (split (far_bits hs) rfl).symm
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr f f)

def pairGate (hj : j ≠ 0) (p : Entry s × Entry s) :
    Gate (pairIndex hs p).1 (pairIndex hs p).2 :=
  joinGate hs (gate p.1.1 p.1.2) (reflectGate hj m (gate p.2.1 p.2.2))

def pairMatrix (M : Matrix (Row s) (Row s) ℂ) :
    Matrix (Row (s ∪ Support.flip j m s)) (Row (s ∪ Support.flip j m s)) ℂ :=
  MatrixAction.join (far_bits hs) M (conjugateMatrix (reflected j m s) M)

theorem pair_entry (M : Matrix (Row s) (Row s) ℂ) (p q : Entry s) :
    pairMatrix hs M (pairIndex hs (p,q)).1 (pairIndex hs (p,q)).2 =
      M p.1 p.2 * conj (M q.1 q.2) := by
  let f := split (far_bits hs) rfl
  let e := reflected j m s
  let N := conjugateMatrix e M
  change M (f (f.symm (p.1,e q.1))).1 (f (f.symm (p.2,e q.2))).1 *
    N (f (f.symm (p.1,e q.1))).2 (f (f.symm (p.2,e q.2))).2 = _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact congrArg (M p.1 p.2 * ·) (conjugateMatrix_apply e M q.1 q.2)

theorem pair_value (hj : j ≠ 0) (p q : Entry s) (σ : Config) :
    Block.value (pairGate hs hj (p,q)) σ = Block.value (gate p.1 p.2) σ *
      conj (Block.value (gate q.1 q.2) (reflection j m σ)) := by
  exact (value_joinGate hs (gate p.1 p.2) (reflectGate hj m (gate q.1 q.2)) σ).trans
    (congrArg (Block.value (gate p.1 p.2) σ * ·) (value_reflectGate hj m (gate q.1 q.2) σ))

theorem expansion_square (hj : j ≠ 0) (M : Matrix (Row s) (Row s) ℂ) (σ : Config) :
    expansion (pairMatrix hs M) (pairIndex hs) (pairGate hs hj) σ =
      kernel M σ * conj (kernel M (reflection j m σ)) := by
  rw [expansion,Fintype.sum_prod_type]
  unfold kernel expansion
  rw [map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pair_entry,pair_value,map_mul]
  exact mul_mul_mul_comm _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Assembly
end

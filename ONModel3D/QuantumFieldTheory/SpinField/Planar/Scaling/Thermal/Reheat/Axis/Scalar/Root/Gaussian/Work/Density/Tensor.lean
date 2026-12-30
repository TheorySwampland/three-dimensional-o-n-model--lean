module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Limit.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Project

/-! Express each thermal strain reading by ordinary derivatives of the steady velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open Stress.Fixed.Construction.Mesh
open NonGaussian QFTInfra.Foundation
open Stress (position strain)
open Stress.Fixed (Observable)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity linearArray)
open Selection.Network.Eliminate.Origin.Cap.Traction (current)
open Design (fraction fraction_pos fraction_le)

variable {S : LatticeFamily} {Q : FieldLaw 2} {d : Design} {m : ℕ}

def gradient (P : Potential) (x : Point 2) (i j : Fin 3) :=
  fderiv ℝ (velocity P j) x (Pi.single i 1)

def Sequence.localTensor (q : Sequence S Q) (d : Design) (j i : ℕ)
    (P : Potential) (a : Site) : Observable :=
  linearArray (XY.freeState (q.b i)) d.window (Grid.heights d.k d.height)
    d.k d.A P (fraction j) (q.n i) a

theorem Sequence.localTensor_apply (q : Sequence S Q) (d : Design) (j i : ℕ)
    (P : Potential) (a : Site) (σ : SpinConfiguration 2) :
    q.localTensor d j i P a σ =
      ∑ p, ∑ t, gradient P (position (mesh (q.n i)) a) p t * q.table d j i p t σ := by
  let x := position (mesh (q.n i)) a
  change (∑ p, ∑ t, strain (velocity P) x p t * q.table d j i p t σ) = _
  have h₁ (p t : Fin 3) : q.table d j i p t σ = q.table d j i t p σ :=
    congrArg ((q.n i:ℝ)^3 * ·) ((Grid.tensor_symmetric
      (d.scalar (q.b i) (q.n i) (fraction j)) σ).apply t p)
  have h₂ (p t : Fin 3) : strain (velocity P) x p t =
      (gradient P x p t + gradient P x t p) / 2 := rfl
  simp only [h₂,Fin.sum_univ_three,h₁ 1 0,h₁ 2 0,h₁ 2 1]
  dsimp only [x]
  ring

theorem Sequence.continuous_localTensor (q : Sequence S Q) (d : Design) (j i : ℕ)
    (P : Potential) (a : Site) : Continuous (q.localTensor d j i P a) := by
  rw [funext (q.localTensor_apply d j i P a)]
  exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun t _ =>
    (q.table_continuous d j i p t).const_mul _

theorem Sequence.entry_localTensor (q : Sequence S Q) (d : Design) (j i : ℕ)
    (P : Potential) (a : Site) (l : Fin m → Fin 2) (w : Fin m → Site) :
    entry (q.b i) (q.z i) (q.localTensor d j i P a) l w =
      ∑ p, ∑ t, gradient P (position (mesh (q.n i)) a) p t *
        entry (q.b i) (q.z i) (q.table d j i p t) l w := by
  let x := position (mesh (q.n i)) a
  let X (p t : Fin 3) (σ : SpinConfiguration 2) := gradient P x p t * q.table d j i p t σ
  have hc (p t : Fin 3) : Continuous (X p t) := (q.table_continuous d j i p t).const_mul _
  have he : q.localTensor d j i P a = fun σ => ∑ p, ∑ t, X p t σ :=
    funext (q.localTensor_apply d j i P a)
  rw [he,Read.Turn.entry_sum _ _ _ (F := fun p σ => ∑ t, X p t σ)
    (fun p _ => continuous_finsetSum _ fun t _ => hc p t)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Read.Turn.entry_sum _ _ _ (F := X p) (fun t _ => hc p t)]
  exact Finset.sum_congr rfl fun t _ => Read.entry_smul _ _ _ _ _ _

theorem limit_density (d : Design) (S : LatticeFamily) (Q : FieldLaw 2) (l : Fin m → Fin 2)
    (P : Potential) (y : Config 2 m) (x : Point 2) :
    Motion.density (d.limitTensor S Q) l (Selection.Network.Eliminate.Origin.Cap.Traction.current P) y x =
      ∑ p, ∑ t, gradient P x p t * d.limitTensor S Q m l (relative y x) p t 0 := by
  have hz : Root.relative (Root.relative y x) 0 = Root.relative y x :=
    funext fun _ => sub_zero _
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm]
  simp only [Design.limitTensor,hz]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end

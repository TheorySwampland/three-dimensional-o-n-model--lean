module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal.Compact
import Mathlib.Tactic.Abel

/-! # Explicit solenoidal corrections of the source tensor -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

open QFTInfra.LatticeMaximalCorrelation (shift_sum)

def grid (U : Column) (σ : SpinConfiguration 2) (i : Fin 3) (x : Site) : ℝ :=
  shift x (U i) σ

theorem grid_step (U : Column) (σ : SpinConfiguration 2) (i j : Fin 3) (x : Site) :
    shift x (centeredStep j (U i)) σ =
      Difference.delta j (grid U σ i) (x + step 0) := by
  rw [centeredStep_formula,shift_sub,shift_shift,shift_shift]
  simp only [grid,Difference.delta,Pi.sub_apply,add_assoc,add_sub_assoc]

theorem grid_divergence (U : Column) (σ : SpinConfiguration 2) (x : Site) :
    shift x (divergence U) σ = Difference.divergence (grid U σ) (x + step 0) := by
  simp only [divergence,shift_sum,Finset.sum_apply,grid_step,Difference.divergence]

/-- A compact correction built from any column of local observables.
Both derivatives have the same one-layer displacement. -/
def curl (j : Fin 3) (U : Column) : Column := fun i =>
  centeredStep j (U i) - if i = j then divergence U else 0

theorem Ready.curl {U : Column} (h : Ready U) (j : Fin 3) : Ready (curl j U) := by
  intro i
  refine ((h i).centeredStep j).sub ?_
  split
  · exact h.local_divergence
  exact Localized.zero

theorem grid_curl (U : Column) (σ : SpinConfiguration 2) (i j : Fin 3) (x : Site) :
    grid (curl j U) σ i x = Solenoidal.turn j (grid U σ) i (x + step 0) := by
  rw [grid,curl,shift_sub,Pi.sub_apply,grid_step,Solenoidal.turn]
  split
  · rw [grid_divergence]
  rfl

theorem curl_closed (j : Fin 3) (U : Column) : divergence (curl j U) = 0 := by
  funext σ
  have he := grid_divergence (curl j U) σ 0
  rw [QFTInfra.LatticeMaximalCorrelation.shift_zero,zero_add] at he
  rw [he]
  have hc := Solenoidal.closed j (grid U σ) (step 0 + step 0)
  refine Eq.trans ?_ hc
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Difference.delta,Difference.delta,grid_curl,grid_curl,
    show step 0 + step i + step 0 = step 0 + step 0 + step i by abel,sub_add_eq_add_sub]

theorem divergence_correction (U V : Column) (j : Fin 3) :
    divergence (U - curl j V) = divergence U := by
  rw [divergence_sub,curl_closed,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end

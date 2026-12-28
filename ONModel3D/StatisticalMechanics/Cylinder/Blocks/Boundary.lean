module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Face
public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Identity
import Mathlib.Tactic

/-! The conditional residual flux on a box is a sum over its six faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open FixedCenter.Large.Sign (Blind)

variable {N : ℕ+} {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    {β h : ℝ} {p : Site →+ X} {c : Fin N}

def incoming (β : ℝ) (p : Site →+ X) (h : ℝ) (c : Fin N) (d : Fin 3)
    (i : X) (σ : X → Spin N) :=
  bond (cov β p h) c (i - step p d) i σ

theorem continuous_incoming (c : Fin N) (d : Fin 3) (i : X) :
    Continuous (incoming β p h c d i) :=
  continuous_bond continuous_cov c _ _

theorem boundary_eq (B : Finset X) (σ : X → Spin N) :
    boundary β p h c B σ = β * ∑ d : Fin 3, ∑ i ∈ B,
      (incoming β p h c d (i + step p d) σ - incoming β p h c d i σ) := by
  unfold boundary flux
  rw [← mul_sum, sum_comm]
  simp only [incoming, add_sub_cancel_right]

theorem boundary_univ : boundary β p h c univ = 0 := by
  funext σ
  rw [boundary_eq, Pi.zero_apply]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun d _ => ?_)
  rw [sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (step p d)) (fun i => incoming β p h c d i σ)

omit [Fintype X] [DecidableEq X] in
theorem point_succ (p : Site →+ X) (d : Fin 3) (i : X) (y : Site) (l : ℕ) :
    i + p (point d y (l+1)) = i + p (point d y l) + step p d := by
  rw [point, point, succ_nsmul, ← add_assoc, map_add, step, add_assoc]

omit [Fintype X] in
theorem telescope {k : ℕ} (hi : Set.InjOn p (Typical.cube k : Set Site))
    (i : X) (d : Fin 3) (g : X → ℝ) :
    (∑ x ∈ box p i k, (g (x + step p d) - g x)) =
      ∑ y ∈ face k d, (g (i + p (point d y k)) - g (i + p (point d y 0))) := by
  rw [sum_box hi, sum_cube k d]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [← point_succ]
  exact sum_range_sub (fun l => g (i + p (point d y l))) k

theorem boundary_box {k : ℕ} (hi : Set.InjOn p (Typical.cube k : Set Site))
    (i : X) (σ : X → Spin N) :
    boundary β p h c (box p i k) σ = β * ∑ d : Fin 3, ∑ y ∈ face k d,
      (incoming β p h c d (i + p (point d y k)) σ -
       incoming β p h c d (i + p (point d y 0)) σ) := by
  rw [boundary_eq]
  exact congrArg (β * ·) (sum_congr rfl fun d _ =>
    telescope hi i d (fun x => incoming β p h c d x σ))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end

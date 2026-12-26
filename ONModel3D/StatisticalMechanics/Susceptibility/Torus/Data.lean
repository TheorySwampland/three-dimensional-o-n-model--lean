module

public import ONModel3D.StatisticalMechanics.Susceptibility.Field
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Graph
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Side
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Limit

/-! Homogeneous nearest-neighbor parameters with three free directions before the test field is added. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Torus

open Finset MeasureTheory PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter
open Stiffness.Slab (profile torusKernel fieldKernel)
open ExternalField.Decay (graphAction)

variable {N : ℕ+} {D β : ℝ} {L : Side}

structure Data (N : ℕ+) (D : ℝ) where
  β : ℝ
  i : Fin N
  j : Fin N
  k : Fin N
  w : Fin N → ℝ
  pos : 0 < β
  upper : β ≤ D
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  free_i : w i = 0
  free_j : w j = 0
  free_k : w k = 0
  background : w = 0 ∨ ∃ (l : Fin N) (a : ℝ), l ≠ i ∧ l ≠ j ∧ l ≠ k ∧
    5 ≤ N.val ∧ 0 ≤ a ∧ a ≤ 1 ∧ w = fun c => if c = l then a else 0

abbrev Edge (L : Side) := Cube L × Fin 3

theorem off (e : Edge L) : e.1 ≠ Large.target (project L) e := by
  rw [Large.target]
  intro he
  exact Threshold.step_ne_zero L e.2 (add_left_cancel (by rw [← he,add_zero] :
    e.1 + project L (Pi.single e.2 1) = e.1 + 0))

theorem degree (x : Cube L) :
    (univ.filter fun e : Edge L => e.1 = x ∨ Large.target (project L) e = x).card ≤ 6 := by
  have h := FixedCenter.Moderate.Closure.degree_le (show (0:ℝ) ≤ 1 by norm_num) (project L) x
  simpa only [sum_boole,mul_one,Nat.cast_le_ofNat] using h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Torus
end

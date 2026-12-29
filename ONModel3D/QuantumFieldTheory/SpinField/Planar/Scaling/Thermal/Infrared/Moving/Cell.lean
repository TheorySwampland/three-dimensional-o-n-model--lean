module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Cell.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component

/-! Take the two scalar coordinates of each magnetic window.
The readout undoes the common field normalization before evaluation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical QFTInfra.Foundation

theorem Cylinder.encode {D : Set (Point 2)} (c : Cylinder D) :
    ∃ X : Cell D, ∀ ω : Field 2, X.row.apply (Real.sqrt 2 • ω) = c.value ω := by
  let I := Fin c.count × Fin (2 : ℕ+)
  let e := Fintype.equivFin I
  let read (x : Fin (Fintype.card I) → ℝ) (j : Fin c.count) :=
    (∑ k : Fin (2 : ℕ+), x (e (j,k))) / Real.sqrt 2
  have hr : Continuous read := continuous_pi fun j =>
    (continuous_finsetSum Finset.univ (fun k _ => continuous_apply (e (j,k)))).div_const _
  let X : Cell D :=
    { n := Fintype.card I
      color := fun i => (e.symm i).2
      test := fun i => projectTest (N := 2) (e.symm i).2 (c.test (e.symm i).1)
      inside := fun i => ⟨hasCompactSupport_projectTest (c.inside _).1 _,
        (tsupport_projectTest_subset (N := 2) _ _).trans (c.inside _).2⟩
      rule := fun x => c.read (read x)
      continuous := c.read.continuous.comp hr
      bound := fun x => c.bound (read x) }
  refine ⟨X,fun ω => ?_⟩
  apply congrArg c.read
  funext j
  change (∑ k : Fin (2 : ℕ+), (Real.sqrt 2 • ω) (componentTest
    (e.symm (e (j,k))).2 (projectTest (N := 2) (e.symm (e (j,k))).2
      (c.test (e.symm (e (j,k))).1)))) / Real.sqrt 2 = ω (c.test j)
  simp only [Equiv.symm_apply_apply,smul_apply,smul_eq_mul]
  rw [← Finset.mul_sum,← map_sum, sum_component_project,mul_div_cancel_left₀ _ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

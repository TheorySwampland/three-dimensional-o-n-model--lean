module

public import ONModel3D.StatisticalMechanics.Cylinder.Frame.Action

/-! Choose a Borel orthogonal frame over the sphere by reflection in the bisector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Frame

open MeasureTheory Vacuum Direction PhaseDiagram
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal

variable {N L : ℕ+}

def pick (x : Spin N) : GroupO N :=
  asMatrix (ℝ ∙ ((north N).val - x.val))ᗮ.reflection

theorem pick_spec (x : Spin N) : column (pick x) = x := by
  apply Subtype.ext
  change orthogonal _ (north N).val = _
  rw [pick, asMatrix_apply]
  exact Submodule.reflection_sub ((norm_eq_of_mem_sphere _).trans (norm_eq_of_mem_sphere _).symm)

theorem pick_apply (v : SpinSpace N) : Measurable fun x : Spin N => orthogonal (pick x) v := by
  simp only [pick, asMatrix_apply, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  have hc : Continuous fun x : Spin N => (north N).val - x.val :=
    continuous_const.sub continuous_subtypeVal
  have hq : Measurable fun x : Spin N =>
      ⟪(north N).val - x.val, v⟫_ℝ / (‖(north N).val - x.val‖ ^ 2) :=
    (hc.inner continuous_const).measurable.div (hc.norm.pow 2).measurable
  exact (((hq.smul hc.measurable).const_smul (2 : ℕ)).sub measurable_const).neg

theorem entry (g : GroupO N) (i j : Fin N) :
    g.val i j = orthogonal g (EuclideanSpace.single j 1) i := by
  change _ = g.val.mulVec (fun k => (EuclideanSpace.single j (1 : ℝ)) k) i
  simp [Matrix.mulVec, dotProduct]

theorem measurable_pick (N : ℕ+) : Measurable (pick (N := N)) := by
  have hm : Measurable (fun x : Spin N => (pick x).val) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [entry]
    exact (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).measurable.comp (pick_apply _)
  exact hm.subtype_mk

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Frame
end

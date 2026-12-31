module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Atom

/-! Read the projection against a bounded Borel test and evaluate it on every finite analytic combination of input atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit

open Recovery.Letter.Restart.Symmetry (Signed)
open Letter.Period.Magnetic (N)
open Slot (Mass Local)
open scoped Classical

variable {κ ι : Type} [Fintype ι] {F : Frame κ} {u : ℝ}
local notation "G" => Signed (Fin 2)

theorem project_at (x : Fin 2 → Mass F u) (i : Fin 2) :
    project x i = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, g.sign i • push g⁻¹ (x (g.perm i)) := by
  rw [project_apply,Pi.smul_apply,Finset.sum_apply]
  rfl

theorem eval_project (x : Fin 2 → Mass F u) (i : Fin 2) (f : Table.Map (Local F u)) :
    N.eval _ (project x i) f =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, g.sign i * N.eval _ (x (g.perm i)) (pull g⁻¹ f) := by
  simp only [project_at,map_smul,map_sum,_root_.smul_apply,_root_.sum_apply,
    smul_eq_mul,eval_push]

theorem project_input (I : Fin 2 → Atom ι F u) (η : Wide) (z : ι → ℝ) :
    project (fun i => (I i).input η z) = fun i => (Atom.orbit I i).input η z := by
  funext i
  rw [project_at,Atom.orbit_input,Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Atom.input,map_sum,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,push_point,Atom.multiplier]
  simp only [smul_smul]
  congr 1
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit
end

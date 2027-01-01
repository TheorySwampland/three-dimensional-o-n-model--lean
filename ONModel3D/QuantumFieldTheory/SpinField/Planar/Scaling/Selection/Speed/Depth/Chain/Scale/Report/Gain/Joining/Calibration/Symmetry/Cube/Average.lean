module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Push

/-! The internal part agrees exactly with the original signed
action on the graph alphabet. In particular it preserves the
relation of having identical exterior observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Group3 Signed)
open Slot (Local Mass Room)
open Letter.Period.Magnetic

variable {κ A : Type} [Fintype A] {F : Frame κ} {u γ : ℝ} {η : Wide}
    {h : Room F u η γ} {o : F.Tables}
    (hp : Preserves F (Flow.value F.cost F.period_pos o η.width))
    (ρ : Group3 →* Equiv.Perm A)

theorem internal (s : Signed (Fin 2)) (x : Mass F u) :
    push (1,s) x = Mark.Orbit.push s x := by
  have he (i : Item) : item (1,s) i = Mark.Orbit.changeItem s i := by
    have ht (z : QFTInfra.Foundation.Point 2) :
        Recovery.Letter.Restart.Symmetry.point_linear 1 z = z := by
      rw [Recovery.Letter.Restart.Symmetry.point_linear_apply,map_one]
      rfl
    cases i <;> simp only [item,Sum.map_inl,Sum.map_inr,ht] <;> rfl
  have ht (w : Local F u) : turn (1,s) w = Mark.Orbit.turn s w :=
    Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i => he (w.val.2 i))))
  apply N.ext
  intro f
  rw [eval_push,Mark.Orbit.eval_push]
  exact congrArg (N.eval _ x) (Table.ext fun w => by rw [pull_at,Mark.Orbit.pull_at,ht])

include hp

omit [Fintype A] in
theorem project {X Y : A → Mass F u} (hs : ∀ a, Same h o (X a) (Y a)) (a : A) :
    Same h o (Initial.Orbit.project ρ X a) (Initial.Orbit.project ρ Y a) := by
  simp only [Initial.Orbit.project_apply,Pi.smul_apply,Finset.sum_apply,Initial.Orbit.action_apply]
  refine Same.smul (same_sum fun s => ?_) _
  rw [← internal,← internal]
  exact Same.push hp _ (hs _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end

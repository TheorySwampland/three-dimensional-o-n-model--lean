module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Grade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Positive

/-! Inverse compensation commutes with color projection and with
shrinking. A marked chain contributes the weight of its new marks,
which changes the scale on the Laurent line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow Network.Flow.Slot Letter.Period.Magnetic
open Initial (Tested)
open Initial.Window (shrink reduced shrink_point shrink_tested)
open Recovery.Letter.Restart.Symmetry (Signed)
open Mark.Orbit (push push_point project project_at)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u a γ γ' : ℝ} {η : Wide}
    (ha : 1 ≤ a)

local notation "E" => Mass F u

theorem intertwine (η : Wide) {A B : E →L[ℝ] E}
    (hA : ∀ L, Tested (fun x => N.eval _ (A x) L))
    (hB : ∀ L, Tested (fun x => N.eval _ (B x) L))
    (h : ∀ w, A (tilt ha (point η w)) = tilt ha (B (point η w))) (x : E) :
    A (tilt ha x) = tilt ha (B x) := by
  apply N.ext
  intro L
  have hl : Tested (fun z => N.eval _ (A (tilt ha z)) L) := by
    obtain ⟨V,hV⟩ := hA L
    obtain ⟨W,hW⟩ := tested_tilt ha V
    exact ⟨W,fun z => (hV _).trans (hW z)⟩
  have hr : Tested (fun z => N.eval _ (tilt ha (B z)) L) := by
    obtain ⟨V,hV⟩ := tested_tilt ha L
    obtain ⟨W,hW⟩ := hB V
    exact ⟨W,fun z => (hV _).trans (hW z)⟩
  exact congrFun (hl.ext_point η hr fun w => congrArg (fun M => N.eval _ M L) (h w)) x

theorem shrink_tilt (h : Room F u η γ) (h' : Room F u η γ') (n : ℕ) (x : E) :
    shrink h n (tilt ha x) = tilt ha (shrink h' n x) := by
  refine intertwine ha η (shrink_tested h n) (shrink_tested h' n) (fun w => ?_) x
  rw [tilt_point,atom,map_smul,shrink_point,shrink_point,tilt_point,atom]
  have he : count (reduced h' n w).val.2 = count w.val.2 := count_scale _ _
  rw [he]
  rfl

theorem push_tilt (η : Wide) (s : Signed (Fin 2)) (x : E) :
    push s (tilt ha x) = tilt ha (push s x) := by
  have ht (L : Table.Map (Local F u)) : Tested (fun z => N.eval _ (push s z) L) :=
    ⟨Mark.Orbit.pull s L,fun _ => rfl⟩
  refine intertwine ha η ht ht (fun w => ?_) x
  have he : count (Mark.Orbit.turn s w).val.2 = count w.val.2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change (Mark.Orbit.changeItem s (w.val.2 i)).marks = _
    cases w.val.2 i <;> rfl
  rw [tilt_point,atom,map_smul,push_point,map_smul,tilt_point,atom,he,smul_comm]

theorem project_tilt (η : Wide) (X : Fin 2 → E) :
    project (fun i => tilt ha (X i)) = fun i => tilt ha (project X i) := by
  funext i
  simp only [project_at,map_smul,map_sum,push_tilt ha η]

theorem advance_tilt (h : Room F u η γ) (h' : Room F u η γ') (he : a*γ = γ')
    (n : ℕ) (x : E) :
    (a • h.advance n) (tilt ha x) = tilt ha (h'.advance n x) := by
  have ht (L : Table.Map (Local F u)) :
      Tested (fun z => N.eval _ ((a • h.advance n) z) L) := by
    simp only [_root_.smul_apply,map_smul,smul_eq_mul]
    exact (Initial.Normal.advance h n L).mul _
  refine intertwine ha η ht (Initial.Normal.advance h' n) (fun w => ?_) x
  rw [tilt_point,advance_atom h (one_pos.trans_le ha),he,h'.advance_point,map_smul,tilt_point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end

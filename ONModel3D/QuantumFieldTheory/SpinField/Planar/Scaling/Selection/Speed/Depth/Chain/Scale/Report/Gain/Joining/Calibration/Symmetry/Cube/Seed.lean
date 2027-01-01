module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Start.Action

/-! The Letter.Period.Magnetic.Recovery.Local.Start.initial point is a vacuum and two magnetic legs at the
origin. It is fixed exactly, before testing the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow
open Recovery.Letter
open Restart.Symmetry (Group3 Signed bits point_linear)
open Slot (Mass Room point)
open Letter.Period.Magnetic

open Letter.Period.Magnetic.Recovery
open Mark.Orbit (polarity)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u γ : ℝ} {η : Wide}
    (h : Room F u η γ) (p : Slot.Placement F u) (ρ : Group3 →* Equiv.Perm A)
    (a Δ : ℝ) (g : Group3)

theorem vacuum : push g (Report.vacuum F u η) = Report.vacuum F u η := by
  let w : Slot.Local F u := ⟨Placement.empty,Placement.valid_empty F u⟩
  have ht : turn g w = w :=
    Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i)))
  have hp : polarity g.2 w.val = 1 := Finset.prod_of_isEmpty (ι := Fin 0) _
  change push g (point η w) = point η w
  rw [push_point,ht,hp,one_smul]

theorem spin_turn (i : Fin 2) :
    push g (Letter.Period.Magnetic.Recovery.Local.Start.spin h p Δ i) = g.2.sign i • Letter.Period.Magnetic.Recovery.Local.Start.spin h p Δ (g.2.perm i) := by
  have he : turn g (h.centerLeg p i) = h.centerLeg p (g.2.perm i) := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j => ?_)))
    change Sum.inl (point_linear g.1 0,F.ends.unit,g.2.perm i) =
      (Sum.inl (0,F.ends.unit,g.2.perm i) : Item)
    rw [map_zero]
  have hs : polarity g.2 (h.centerLeg p i).val = g.2.sign i := by
    change (∏ _ : Fin 1, g.2.sign i) = _
    rw [Fin.prod_univ_one]
  rw [Letter.Period.Magnetic.Recovery.Local.Start.spin,map_smul,push_point,hs,he,smul_comm]
  rfl

theorem fixed_seed :
    letter (bits ρ) action g (Letter.Period.Magnetic.Recovery.Local.Start.initial (A := A) h p a Δ) = Letter.Period.Magnetic.Recovery.Local.Start.initial h p a Δ := by
  funext w
  have hm (i : Fin 2) : Tag.mark i (bits ρ g w) =
      (g⁻¹).2.sign i * Tag.mark ((g⁻¹).2.perm i) w := by
    rw [show bits ρ g = (bits ρ g⁻¹).symm by
      rw [← Equiv.Perm.inv_def,← map_inv,inv_inv]]
    exact Restart.Symmetry.mark (ρ g⁻¹) (g⁻¹).2 i w
  rw [letter_apply,action,Letter.Period.Magnetic.Recovery.Local.Start.initial,Letter.Period.Magnetic.Recovery.Local.Start.seed,map_smul,map_add,vacuum,map_smul,map_sum]
  refine congrArg (_ • ·) (congrArg (_ + ·) (congrArg (a • ·) ?_))
  exact Fintype.sum_equiv (g⁻¹).2.perm _ _ fun i => by
    rw [hm,map_smul,spin_turn,smul_smul,mul_right_comm,← sq,Signed.sign_sq,one_mul]

theorem normalized_seed [Nonempty A] :
    Full.Step.normalized (bits ρ) η (Letter.Period.Magnetic.Recovery.Local.Start.initial (A := A) h p a Δ) :=
  ⟨Letter.Period.Magnetic.Recovery.Local.Start.total _ _ _,
    Letter.Period.Magnetic.Recovery.Local.Start.project h p ρ a Δ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end

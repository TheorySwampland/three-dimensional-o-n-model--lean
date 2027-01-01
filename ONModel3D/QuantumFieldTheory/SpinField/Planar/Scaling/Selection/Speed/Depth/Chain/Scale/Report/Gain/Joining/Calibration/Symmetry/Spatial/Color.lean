module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Compression

/-! The leading coefficient is the same scalar on both sides.
Only its leg and the residual need to be transported. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Group3 Space Spin)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Turn (Same)

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {m : ℕ} {u Δ σ γ : ℝ}
    {S : Report.Step F u Δ σ m A Θ} {β : Group3 →* Equiv.Perm A}
    {U : A → Mass F u} {x : Table.Map F.Tone}

theorem color (hp : Plain β S.mark) (hu : Strong β S.η U) (g : Space) (i : Fin 2) :
    Same S.η (Cube.action (motion g) (Report.colors S.mark U i)) (Report.colors S.mark U i) := by
  intro T ht hT
  rw [Report.colors_apply,map_sum,map_sum,map_sum]
  symm
  refine Fintype.sum_equiv (β (motion g)) _ _ fun a => ?_
  rw [hp,map_smul,map_smul,map_smul,hu (motion g) a T ht hT]

theorem leg (h : Room F u S.η γ) (p : Slot.Placement F u) (o : F.Tables)
    (he : S.op.leg = h.phi p o) (g : Space) (i : Fin 2) :
    Cube.action (motion g) (S.op.leg i x) = S.op.leg i x := by
  rw [he,Cube.action]
  have eq := Cube.spin_turn h p (Slot.dimension o S.η x) (motion g)⁻¹ i
  rw [show ((motion g)⁻¹).2.sign i = 1 from rfl,one_smul] at eq
  exact eq

theorem combined (hp : Plain β S.mark) (hu : Strong β S.η U)
    (hc : Turn.Compresses S.η S.op x)
    (hl : ∀ g i, Cube.action (motion g) (S.op.leg i x) = S.op.leg i x)
    (g : Space) (n : ℕ) (j : Report.Mode A) :
    Same S.η (Cube.action (motion g) (S.combined x U n (mode β g j))) (S.combined x U n j) := by
  cases j with
  | inr a =>
    change Same S.η (Cube.action (motion g) (S.combined x U n (.inr (β (motion g) a)))) _
    rw [S.combined_letter,S.combined_letter]
    exact hu _ _
  | inl i =>
    change Same S.η (Cube.action (motion g) (S.combined x U n (.inl i))) _
    have hi := color hp hu g i
    by_cases hn : n = 0
    · subst n
      rw [S.combined_zero]
      exact hi
    rw [S.combined_color _ _ hn,map_add,map_smul,map_smul,hl]
    exact (Same.refl _).add ((hc.turn (motion g)⁻¹ n _).trans (hc.map n _ _ hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial
end

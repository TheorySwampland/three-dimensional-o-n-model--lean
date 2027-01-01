module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Active

/-! The spatial permutation preserves every occupied distance and
therefore the actual enlargement chosen by the magnetic step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Space Group3 digit)
open Letter.Period.Magnetic
open Report (Mode Fourier Active zone Grading)
open Packing (Grid gap nearest nearest_link nearest_le nearest_le_one)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {m : ℕ}
    {r Δ u σ : ℝ} (g : Space) (s : Active m r)

theorem distance (i j : Grid m) :
    Packing.gap m (digit g m i) (digit g m j) = Packing.gap m i j := by
  rw [← Report.center_gap,← Report.center_gap]
  have h (i : Grid m) : Report.center (digit g m i) =
      Recovery.Letter.Restart.Symmetry.point_linear g (Report.center i) := Cube.center_digit (motion g) m i
  rw [h i,
    h j,← map_sub,LinearIsometryEquiv.norm_map]

theorem near (i : Grid m) :
    nearest (Packing.gap m) (move g s).val (digit g m i) = nearest (Packing.gap m) s.val i := by
  apply le_antisymm
  · rcases nearest_link (Packing.gap m) s.val i with he|⟨j,hj,hne,he⟩
    · rw [he]; exact nearest_le_one _ _ _
    rw [he,← distance g]
    exact nearest_le _ _ _ ((move_iff g s j).mpr hj) ((digit g m).injective.ne hne)
  rcases nearest_link (Packing.gap m) (move g s).val (digit g m i) with he|⟨j,hj,hne,he⟩
  · rw [he]; exact nearest_le_one _ _ _
  obtain ⟨b,rfl⟩ := (digit g m).surjective j
  rw [he,distance]
  exact nearest_le _ _ _ ((move_iff g s b).mp hj) (fun hb => hne (congrArg _ hb))

theorem depth (D : Grading F m) (i : Grid m) :
    D.depth (move g s).val (digit g m i) = D.depth s.val i := by
  have ht : D.target (move g s).val (digit g m i) = D.target s.val i := by
    rw [Grading.target,near,Grading.target]
  have h := D.level (move g s).val (digit g m i)
  rw [ht] at h
  have h' := D.level s.val i
  apply le_antisymm
  · by_contra! hn
    exact (h.1.trans_lt h'.2).not_ge (pow_le_pow_right₀ D.base.le hn)
  by_contra! hn
  exact (h'.1.trans_lt h.2).not_ge (pow_le_pow_right₀ D.base.le hn)

variable (β : Group3 →* Equiv.Perm A) (S : Report.Step F u Δ σ m A Θ)

theorem level (s : Active m S.r) (j : Fin s.val.card → Mode A) (i : Fin s.val.card) :
    S.depth (move g s) (modes g s β j) (index g s i) = S.depth s j i := by
  rw [Report.Step.depth,Report.Step.depth,placed,modes_apply,Grading.select,
    Grading.select,depth]
  cases j i <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Slot

/-! Once the compressed colours move, so does the whole charged
update, including its exact choice of depth at every active site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Space Group3 digit point_linear)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Report (Mode Active Step)
open Turn (Same)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {m : ℕ} {u Δ σ γ : ℝ}
    (S : Step F u Δ σ m A Θ) (β : Group3 →* Equiv.Perm A)
    (g : Space) (s : Active m S.r) (j : Fin s.val.card → Mode A)

theorem matches_step :
    Matches (S.layout s j) (S.layout (move g s) (modes g s β j)) (motion g) (index g s) := by
  constructor
  · intro i
    change Report.center (Report.site (move g s).val (index g s i)) =
      point_linear g (Report.center (Report.site s.val i))
    rw [placed]
    exact Cube.center_digit (motion g) _ _
  intro i
  change Report.tile F m (S.depth (move g s) (modes g s β j) (index g s i)) =
    Report.tile F m (S.depth s j i)
  rw [level]

variable (x : Table.Map F.Tone) (U : A → Mass F u)

def piece : Mass F u :=
  (S.layout s j).product S.η S.protect S.region.small
    (fun i => S.combined x U (S.depth s j i) (j i))

def coefficient (a : A) := ∑ θ, S.weights.coefficient a θ s.val j

theorem formula (a : A) :
    S.update x U a = ∑ s : Active m S.r, ∑ j, coefficient S s j a • piece S s j x U := by
  rw [S.update_apply,sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun f _ => by rw [coefficient,sum_smul]; rfl

variable (h : Room F u S.η γ)
    (hm : ∀ n j, Same S.η (Cube.action (motion g) (S.combined x U n (mode β g j)))
      (S.combined x U n j))

include h hm in
theorem piece_turn :
    Same S.η (Cube.action (motion g) (piece S (move g s) (modes g s β j) x U))
      (piece S s j x U) := by
  let Y := fun i => S.combined x U
    (S.depth (move g s) (modes g s β j) i) (modes g s β j i)
  have H : Same S.η (Cube.action (motion g) (piece S (move g s) (modes g s β j) x U))
      ((S.layout s j).product S.η h.fit.one h.upper
        (fun i => Cube.action (motion g) (Y (index g s i)))) :=
    fun _ ht hp => (matches_step S β g s j).product h ht hp Y
  refine H.trans (same_product h (S.layout s j) (W := fun i => S.combined x U (S.depth s j i) (j i)) ?_)
  intro i
  unfold Y
  rw [level,modes_apply]
  exact hm _ _

include h hm in
theorem update (hw : Rotates β S.weights) (a : A) :
    Same S.η (Cube.action (motion g) (S.update x U (β (motion g) a))) (S.update x U a) := by
  intro T ht hp
  simp only [formula,map_sum]
  symm
  refine Fintype.sum_equiv (active g m S.r) _ _ (fun s => ?_)
  refine Fintype.sum_equiv (modes g s β) _ _ (fun j => ?_)
  rw [map_smul,map_smul,map_smul]
  have he : coefficient S (move g s) (modes g s β j) (β (motion g) a) = coefficient S s j a :=
    hw.weight g a s j
  exact (congrArg₂ (fun r : ℝ => fun t : ℝ => r • t) he
    (piece_turn S β g s j x U h hm T ht hp)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial
end

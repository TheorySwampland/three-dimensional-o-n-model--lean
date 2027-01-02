module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Plate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Renew
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Around
import Mathlib.Tactic.Linarith

/-! Compare the genuine source sphere with the last enclosing shell. The constants are independent of the number of shells, marks and atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Network Network.Flow Network.Flow.Room
open QFTInfra.Foundation (Point radius)
open Network.Flow.Mark.Book (sphere)
open Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {q s : Flow.Sphere} {w : Flow.Family} {y : Point 2} {L R : ℝ} {n : ℕ}

set_option maxHeartbeats 850000

variable (hf : Fit F) (h : ∀ i, LocalAt F.protect F.ratio.val s (w.2 i))
    (h₁ : 2*s.2.val ≤ QFTInfra.Foundation.radius (y-s.1)) (h₂ : QFTInfra.Foundation.radius (y-s.1) ≤ L*s.2.val)

include hf h h₁

theorem distant_item (i : Fin w.1) :
    QFTInfra.Foundation.radius (y-s.1)/2 ≤ QFTInfra.Foundation.radius (y-(w.2 i).center) := by
  linarith only [triangle y (w.2 i).center s.1,(h i).center (of_fit hf),h₁]

theorem distant_avoids (T : Tuning κ) : Avoids F T w y := by
  intro i _
  refine ((h i).first (of_fit hf)).le.trans ?_
  have hh := distant_item hf h h₁ i
  exact (show s.2.val ≤ QFTInfra.Foundation.radius (y-(w.2 i).center) by linarith only [h₁,hh]).trans
    (le_mul_of_one_le_left (radial_pos _ _) (one_le_pow₀ F.period_gt.le))

theorem distant_lower (hn : w.1 ≠ 0) : QFTInfra.Foundation.radius (y-s.1) / 2 ≤ clearance w y :=
  clearance_ge hn fun i => le_max_of_le_left (distant_item hf h h₁ i)

include h₂

theorem distant_upper (hn : w.1 ≠ 0) : clearance w y ≤ (2*L)*s.2.val := by
  let i : Fin w.1 := ⟨0,Nat.pos_of_ne_zero hn⟩
  refine (clearance_le y i).trans (max_le ?_ ?_)
  · linarith only [triangle y s.1 (w.2 i).center,radius_flip s.1 (w.2 i).center,
      (h i).center (of_fit hf),h₁,h₂,show 0 < s.2.val from s.2.property]
  linarith only [(h i).first (of_fit hf),h₁,h₂,show 0 < s.2.val from s.2.property]

theorem source_cluster (hn : w.1 ≠ 0)
    (hd : 2*reduction F T * s.2.val ≤ QFTInfra.Foundation.radius (y-s.1)) :
    Cluster F.ratio.val 1 (2*L) 1 s (seed (F.around T.fine w y)) := by
  have hh : 1 ≤ 2*L := by
    apply le_of_mul_le_mul_right _ s.2.property
    linarith only [h₁,h₂,show 0 < s.2.val from s.2.property]
  have hlow : s.2.val ≤ (F.around T.fine w y).2.val := by
    apply le_of_mul_le_mul_left _ (reduction_pos F T)
    linarith only [hd,distant_lower hf h h₁ hn,clearance_lt F T hn y]
  have hu : (F.around T.fine w y).2.val ≤ (2*L)*s.2.val :=
    (le_mul_of_one_le_left (F.around T.fine w y).2.property.le
      (one_le_pow₀ F.period_gt.le)).trans
      ((around_le F T.fine hn y).trans (distant_upper hf h h₁ h₂ hn))
  exact ⟨hh,one_pos,hh,count_seed _,le_rfl,
    fun _ => by change QFTInfra.Foundation.radius (y-s.1) ≤ _; linarith only [h₁,h₂,show 0 < s.2.val from s.2.property],
    fun _ => (one_mul s.2.val).le.trans hlow,fun _ => hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end

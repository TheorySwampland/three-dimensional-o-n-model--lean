module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Dual

/-! # The conformal algebra on weak evaluations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Tier.Ward.Velocity

variable {A : Action W} {δ : ℝ} {J : Test W H}

private theorem pull {L : Test W H} {v w : Velocity}
    (he : ∀ F, J.val (bracket A δ v w F) = L.val F) :
    applyTest A δ v (applyTest A δ w J) - applyTest A δ w (applyTest A δ v J) = L := by
  apply applyTest_ext
  intro F
  rw [← he,bracket]
  exact (map_sub J.val _ _).symm

theorem law (h : A.Law) : (action A δ (H := H)).Law where
  dp i J := by
    refine sub_eq_iff_eq_add'.mp (pull (v := D) (w := P i) ?_)
    intro F
    rw [DP h]
    rfl
  dk i J := by
    rw [sub_eq_add_neg]
    refine sub_eq_iff_eq_add'.mp (pull (v := D) (w := K i) ?_)
    intro F
    rw [DK h]
    exact map_neg J.val _
  dt i J := by
    refine sub_eq_zero.mp (pull (v := D) (w := M (i+1) (i+2)) ?_)
    intro F
    rw [DM h,map_zero]
    rfl
  kp i j J := by
    rw [add_sub_assoc,action_M]
    refine sub_eq_iff_eq_add'.mp (pull (v := K i) (w := P j) ?_)
    intro F
    rw [KP h,map_sub J.val,map_smul]
    split_ifs <;> simp only [map_smul,map_zero] <;> rfl
  kk i j J := by
    refine sub_eq_zero.mp (pull (v := K i) (w := K j) ?_)
    intro F
    rw [KK h,map_zero]
    rfl
  mp i j k J := by
    rw [action_M,action_M,add_sub_assoc]
    refine sub_eq_iff_eq_add'.mp (pull (v := M i j) (w := P k) ?_)
    intro F
    rw [MP h,map_sub J.val]
    split_ifs <;> first | rfl | (simp only [map_zero]; rfl)
  rotateK i j k J := by
    rw [action_M,action_M,add_sub_assoc]
    refine sub_eq_iff_eq_add'.mp (pull (v := M i j) (w := K k) ?_)
    intro F
    rw [MK h,map_sub J.val]
    split_ifs <;> first | rfl | (simp only [map_zero]; rfl)
  bracket i j J := by
    rw [action_M]
    refine pull (v := M (i+1) (i+2)) (w := M (j+1) (j+2)) ?_
    intro F
    rw [axes h]
    exact map_neg J.val _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end

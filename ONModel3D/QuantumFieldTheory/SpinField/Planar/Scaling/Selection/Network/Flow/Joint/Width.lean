module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Total

/-! Replace the two slices at the chosen width, and read the
coordinate change at a fixed upper width. This is an affine contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint

open Table (Map)

variable {κ κ' : Type} (F : Frame κ) (H : Frame κ')

abbrev Space := Map (F.Tone ⊕ H.Tone)
abbrev Domain := F.Tables × H.Tables × Space F H

def widen := Table.relax (Sum.elim F.size H.size) (nonneg F.size_nonneg H.size_nonneg)
  (F.measurable_tone.sumElim H.measurable_tone)

@[simp] theorem left_widen (u v : ℝ) (x : Space F H) :
    left (widen F H u v x) = F.widen u v (left x) :=
  left_relax F.size_nonneg H.size_nonneg F.measurable_tone H.measurable_tone u v x

@[simp] theorem right_widen (u v : ℝ) (x : Space F H) :
    right (widen F H u v x) = H.widen u v (right x) :=
  right_relax F.size_nonneg H.size_nonneg F.measurable_tone H.measurable_tone u v x

theorem widen_comp {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) (x : Space F H) :
    widen F H v w (widen F H u v x) = widen F H u w x :=
  DFunLike.congr_fun (Table.relax_comp _ _ _ huv hvw) x

def input (u b : Wide) : Space F H →L[ℝ] Domain F H :=
  ((F.inject u.width).comp left).prod
    (((H.inject u.width).comp right).prod (widen F H u.val b.val))

theorem input_norm (u b : Wide) : ‖input F H u b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,Prod.norm_def,Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_)
  · exact ((F.inject u.width).le_opNorm (left x)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (F.inject_norm _)).trans (left_le x))
  · exact ((H.inject u.width).le_opNorm (right x)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (H.inject_norm _)).trans (right_le x))
  · exact ((widen F H u.val b.val).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Table.contract _ _ _ _ _))

variable (o : F.Tables) (p : H.Tables) {V W : Family → ℝ}

def base (u : ℝ) : Space F H := pair (F.slice o u,H.slice p u)

theorem reference (ho : Steady F.cost F.period_pos o V) (hp : Steady H.cost H.period_pos p W)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    widen F H u v (base F H o p u) = base F H o p v := by
  let a : Wide := ⟨u,hu,huv.trans hv⟩
  let b : Wide := ⟨v,hu.trans huv,hv⟩
  apply Joint.ext
  · simp only [left_widen,base,left_pair]
    exact F.slice_widen ho a b huv
  · simp only [right_widen,base,right_pair]
    exact H.slice_widen hp a b huv

theorem replace (ho : Steady F.cost F.period_pos o V) (hp : Steady H.cost H.period_pos p W)
    (u b : Wide) (hu : u.val ≤ b.val) (x : Space F H) :
    (o,p,base F H o p b.val) + input F H u b (x - base F H o p u.val) =
      (F.put o u.width (left x),H.put p u.width (right x),widen F H u.val b.val x) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change o + F.inject u.width (left (x - base F H o p u.val)) = _
    rw [map_sub,base,left_pair]
    rfl
  · change p + H.inject u.width (right (x - base F H o p u.val)) = _
    rw [map_sub,base,right_pair]
    rfl
  · change base F H o p b.val + widen F H u.val b.val (x - base F H o p u.val) = _
    rw [map_sub,reference F H o p ho hp u.nonneg hu b.le_one,add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint
end

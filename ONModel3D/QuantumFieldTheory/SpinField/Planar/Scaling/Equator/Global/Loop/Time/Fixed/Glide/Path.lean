module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Path.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Tie
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Platform.Definition
import UniqueCFT.Entropy.Loop.Fillet.Weight
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Both motions fill the same rounded corner with a common cutoff, a
horizontal plateau and a fixed terminal ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open Real Set MeasureTheory
open UniqueCFT.Entropy.Sweep.Shoulder (drop rise)
open UniqueCFT.Entropy.Sweep.Shoulder.Fillet

variable {r X L : ℝ}

private theorem measurable_corner {Ω : Type*} [MeasurableSpace Ω] {s x : Ω → ℝ}
    (hs : Measurable s) (hx : Measurable x) (L : ℝ) :
    Measurable (fun p => corner (s p) L (x p)) := by
  unfold corner
  apply Measurable.ite (measurableSet_le hx measurable_const)
  · unfold rise fall drop
    fun_prop
  · fun_prop

private theorem measurable_track (r X L : ℝ) : Measurable (Function.uncurry (track r X L)) := by
  change Measurable (fun p : ℝ × ℝ =>
    if p.2 ≤ jointX X L (L-p.1) then wing r X L (L-p.1) p.2 else corner X L p.2)
  have hj : Measurable (fun p : ℝ × ℝ => jointX X L (L-p.1)) := by
    unfold jointX
    fun_prop
  refine Measurable.ite (measurableSet_le measurable_snd hj) ?_
    (measurable_corner measurable_const measurable_snd L)
  unfold wing jointY jointX rise fall drop
  fun_prop

private theorem monotone_of_velocity {f v : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Ioo a b, 0 ≤ v t) : MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc ?_ ?_
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  intro t ht
  rw [interior_Icc] at ht
  rw [(hd t ht).deriv]
  exact hv t ht

theorem ray_bounds (hX : 0 ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2)) :
    0 ≤ tan L ∧ rise X L ≤ tan L * X := by
  have hc := axis_angle_cos hL
  have hs := (axis_angle_sin hL).le
  have ht : L/2 ∈ Icc (0:ℝ) (1/2) := ⟨by linarith only [hL.1],by linarith only [hL.2]⟩
  have hc' : 0 < cos (L/2) := (by norm_num : (0:ℝ) < 1/2).trans_le (cos_lower ht)
  have hhalf : tan (L/2) ≤ 1 := by
    rw [tan_eq_sin_div_cos]
    exact (div_le_one hc').mpr ((sin_le ht.1).trans (ht.2.trans (cos_lower ht)))
  have hk : sin L ≤ tan L := by
    rw [tan_eq_sin_div_cos,le_div_iff₀ hc]
    exact mul_le_of_le_one_right hs (cos_le_one L)
  refine ⟨hs.trans hk,?_⟩
  rw [rise,half_weight (Ioc_subset_Icc_self hL),mul_comm (tan L)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hs hhalf).trans hk) hX

theorem corner_path (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2)) :
    Platform.Plateau (fun s => corner s L) r X X (rise r L) (rise X L) (tan L) := by
  have hs : ∀ s ∈ Icc r X, 0 < s := fun _ h => hr.trans_le h.1
  have hf : ∀ s ∈ Icc r X, ∀ x ≤ -X, corner s L x = rise s L := by
    intro s ht x hx
    exact corner_flat (hs s ht) hL
      (hx.trans (neg_le_neg ((mul_le_of_le_one_right (hs s ht).le (sin_le_one L)).trans ht.2)))
  have hc (x : ℝ) : ContinuousOn (fun s => corner s L x) (Icc r X) :=
    fun s ht => (corner_deriv (hs s ht) hL x).continuousAt.continuousWithinAt
  refine
    { order := hX
      measurable := measurable_corner measurable_fst measurable_snd L
      continuous := hc
      increasing := fun x => monotone_of_velocity (hc x)
        (fun s ht => corner_deriv (hr.trans ht.1) hL x)
        (fun _ _ => (radial_bounds hL x).1)
      untied := fun s ht => corner_untied (hs s ht) hL
      right := fun x hx => (corner_end (hr.trans_le hX) hL hx).trans (corner_end hr hL hx).symm
      lower := fun s ht x hx => corner_nonneg (hs s ht) hL hx
      slope := fun s ht x hx => corner_end (hs s ht) hL hx
      flat := fun s ht x hx => (hf s ht x hx).trans (hf s ht (-X) le_rfl).symm
      top := fun s ht x => (corner_ceiling (hs s ht) hL x).trans_eq (hf s ht (-X) le_rfl).symm
      first := hf r (left_mem_Icc.mpr hX) (-X) le_rfl
      last := hf X (right_mem_Icc.mpr hX) (-X) le_rfl }

theorem track_path (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2)) :
    Platform.Plateau (track r X L) 0 L X (rise r L) (rise X L) (tan L) := by
  have hp := corner_path hr hX hL
  have hf : ∀ t ∈ Icc 0 L, ∀ x ≤ -X,
      track r X L t x = jointY X L (L-t) + rise r (L-t) := by
    intro t ht x hx
    exact track_flat hr hX hL ht (hx.trans
      (neg_le_neg (mul_le_of_le_one_right (hr.trans_le hX).le (sin_le_one L))))
  refine
    { order := hL.1.le
      measurable := measurable_track r X L
      continuous := track_continuous hr hX hL
      increasing := fun x => monotone_of_velocity (track_continuous hr hX hL x)
        (fun t ht => track_deriv hr hX hL ht x)
        (fun t ht => (speed_bounds hX hL (Ioo_subset_Icc_self ht) x).1)
      untied := fun t ht => track_untied hr hX hL ht
      right := fun x hx => (track_end hr hX hL (right_mem_Icc.mpr hL.1.le) hx).trans
        (track_end hr hX hL (left_mem_Icc.mpr hL.1.le) hx).symm
      lower := fun _ ht _ hx => track_nonneg hr hX hL ht hx
      slope := fun _ ht _ hx => track_end hr hX hL ht hx
      flat := fun t ht x hx => (hf t ht x hx).trans (hf t ht (-X) le_rfl).symm
      top := fun t ht x => (track_ceiling hr hX hL ht x).trans_eq (hf t ht (-X) le_rfl).symm
      first := by rw [track_first]; exact hp.first
      last := by rw [track_last hr hX hL]; exact hp.last }

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end

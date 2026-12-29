module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Derivative.Wing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The moving arc and the fixed arc agree in value at the join.
Their common time derivative there is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open Set Real Filter
open scoped Topology
open UniqueCFT.Entropy.Sweep.Shoulder (drop rise)
open UniqueCFT.Entropy.Sweep.Shoulder.Fillet

variable {r X L t x a : ℝ}

theorem wing_join (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2))
    (ha : a ∈ Icc 0 L) :
    wing r X L a (jointX X L a) = corner X L (jointX X L a) := by
  have hX' := hr.trans_le hX
  have h₀ := (joint_range hX' hL ha).1.2
  have hm : a ∈ Icc (0:ℝ) (1/2) := ⟨ha.1,ha.2.trans hL.2⟩
  have he : jointX X L a - -(X*sin L) = X*sin a := by unfold jointX; ring
  rw [wing,fall_end hr hm (by ring),add_sub_cancel_right,corner,ite_eq_left h₀,
    fall,he,max_eq_right (mul_nonneg hX'.le (angle_sin hm)),drop_sin hX'
      ((by norm_num : (0:ℝ) ≤ 1/2).trans (cos_lower hm)),jointY,rise]
  ring

theorem speed_fixed (hr : 0 < r) (hL : L ∈ Ioc (0:ℝ) (1/2))
    (ht : t ∈ Icc 0 L) (hx : jointX X L (L-t) ≤ x) : speed r X L t x = 0 := by
  unfold speed normal
  dsimp only
  rw [phase_right hr (turn_range hL ht) (by simpa using sub_nonneg.mpr hx),
    sub_self,sin_zero,mul_zero,zero_div]

theorem track_deriv (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2))
    (ht : t ∈ Ioo 0 L) (x : ℝ) :
    HasDerivAt (fun v => track r X L v x) (speed r X L t x) t := by
  have hc : Continuous (fun v => jointX X L (L-v)) := by unfold jointX; fun_prop
  have hleft (i : ℝ) (hi : x ≤ jointX X L (L-i)) :
      track r X L i x = wing r X L (L-i) x := ite_eq_left hi
  have hright (i : ℝ) (hi : jointX X L (L-i) < x) :
      track r X L i x = corner X L x := ite_eq_right hi.not_ge
  rcases lt_trichotomy x (jointX X L (L-t)) with hx|he|hx
  · refine (wing_deriv hr hL ht hx.le).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx)] with i hi
    exact hleft i hi.le
  · rw [speed_fixed hr hL (Ioo_subset_Icc_self ht) he.ge]
    have hd := wing_deriv hr hL ht he.le
    rw [speed_fixed hr hL (Ioo_subset_Icc_self ht) he.ge] at hd
    have hl : HasDerivWithinAt (fun i => track r X L i x) 0
        {i | x ≤ jointX X L (L-i)} t :=
      hd.hasDerivWithinAt.congr hleft (hleft _ he.le)
    have h := hleft t he.le
    rw [he,wing_join hr hX hL ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1.le⟩,← he] at h
    have hr' : HasDerivWithinAt (fun i => track r X L i x) 0
        {i | jointX X L (L-i) < x} t :=
      (hasDerivAt_const t (corner X L x)).hasDerivWithinAt.congr hright h
    have hu := hl.union hr'
    rwa [show {i | x ≤ jointX X L (L-i)} ∪ {i | jointX X L (L-i) < x} = Set.univ by
      ext i; exact iff_of_true (le_or_gt x (jointX X L (L-i))) trivial,hasDerivWithinAt_univ] at hu
  rw [speed_fixed hr hL (Ioo_subset_Icc_self ht) hx.le]
  refine (hasDerivAt_const t (corner X L x)).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with i hi
  exact hright i hi

theorem track_continuous (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2)) (x : ℝ) :
    ContinuousOn (fun v => track r X L v x) (Icc 0 L) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.if_le (f := fun _ : Icc (0:ℝ) L => x)
    (g := fun v => jointX X L (L-v.val)) (f' := fun v => wing r X L (L-v.val) x)
    (g' := fun _ => corner X L x) ?_ continuous_const continuous_const ?_ ?_
  · unfold wing jointY rise fall drop jointX
    fun_prop
  · unfold jointX
    fun_prop
  intro v hv
  rw [hv]
  exact wing_join hr hX hL ⟨sub_nonneg.mpr v.property.2,sub_le_self _ v.property.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end

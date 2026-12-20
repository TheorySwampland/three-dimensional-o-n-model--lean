module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.CutBody

/-! The volume median of a nonzero linear coordinate on a body exists,
is unique, depends continuously on the normal, and is odd. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {v : E} {b : ℝ} {f : E → ℝ}

def Median (K : Set E) (v : E) (b : ℝ) : Prop :=
  volume.real (cut K v b) = volume.real K / 2

theorem Median.opposite (hb : Median K v b) (hk : Body K) (hv : v ≠ 0) :
    Median K (-v) (-b) := by
  have ha := volume_cut_add hv b hk.compact
  unfold Median at *
  linarith

theorem Median.positive (hb : Median K v b) (hk : Body K) : 0 < volume.real (cut K v b) :=
  (half_pos hk.positive).trans_eq hb.symm

theorem Median.le {a : ℝ} (hb : Median K v b) (ha : Median K v a)
    (hk : Body K) (hv : v ≠ 0) : b ≤ a := by
  by_contra! h
  exact (hk.strict_cut h (ha.positive hk) ((hb.opposite hk hv).positive hk)).ne (ha.trans hb.symm)

theorem Median.unique {a : ℝ} (hb : Median K v b) (ha : Median K v a)
    (hk : Body K) (hv : v ≠ 0) : b = a :=
  le_antisymm (hb.le ha hk hv) (ha.le hb hk hv)

theorem Body.exists_median (hk : Body K) (hv : v ≠ 0) : ∃ b, Median K v b := by
  obtain ⟨r,hr⟩ := hk.compact.exists_bound_of_continuousOn (innerSL ℝ v).continuous.continuousOn
  have hs (x : E) (hx : x ∈ K) : -r ≤ ⟪v,x⟫_ℝ ∧ ⟪v,x⟫_ℝ ≤ r :=
    abs_le.mp (by simpa only [Real.norm_eq_abs,innerSL_apply_apply] using hr x hx)
  obtain ⟨x,hx⟩ := hk.nonempty
  have hr' : -r-1 ≤ r := by linarith [hs x hx]
  have hl : cut K v (-r-1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy,ht⟩
    exact (show -r-1 < ⟪v,y⟫_ℝ by linarith [hs y hy]).not_ge ht
  have hu : cut K v r = K := inter_eq_left.mpr (fun y hy => (hs y hy).2)
  have hc : Continuous (fun b => volume.real (cut K v b)) := by
    apply continuous_iff_continuousAt.mpr
    intro b
    exact (continuousAt_volume_cut hv b hk.compact).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hp : volume.real K / 2 ∈ Icc (volume.real (cut K v (-r-1))) (volume.real (cut K v r)) := by
    rw [hl,hu,measureReal_empty]
    exact ⟨(half_pos hk.positive).le,half_le_self hk.positive.le⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc hr' hc.continuousOn hp
  exact ⟨t,ht⟩

open scoped Classical in
def Body.median (hk : Body K) (v : E) : ℝ :=
  if h : v = 0 then 0 else Classical.choose (hk.exists_median h)

theorem Body.is_median (hk : Body K) (hv : v ≠ 0) : Median K v (hk.median v) := by
  rw [median,dite_eq_right hv]
  exact Classical.choose_spec _

theorem Body.median_neg (hk : Body K) (hv : v ≠ 0) : hk.median (-v) = -hk.median v :=
  (hk.is_median (neg_ne_zero.mpr hv)).unique ((hk.is_median hv).opposite hk hv) hk
    (neg_ne_zero.mpr hv)

theorem Body.continuousAt_median (hk : Body K) (hv : v ≠ 0) : ContinuousAt hk.median v := by
  have hc (b : ℝ) : ContinuousAt (fun w => volume.real (cut K w b)) v :=
    (continuousAt_volume_cut hv b hk.compact).comp (f := fun w => (w,b))
      (continuousAt_id.prodMk continuousAt_const)
  have hm := hk.is_median hv
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hs : volume.real (cut K v a) < volume.real K / 2 :=
      lt_of_le_of_ne ((hk.cut_mono v ha.le).trans_eq hm) (fun h =>
        ha.ne (Median.unique h hm hk hv))
    filter_upwards [(hc a).tendsto.eventually_lt_const hs,eventually_ne_nhds hv] with w hw hw'
    exact lt_of_not_ge (fun h => hw.not_ge
      ((hk.is_median hw').symm.trans_le (hk.cut_mono w h)))
  · intro a ha
    have hs : volume.real K / 2 < volume.real (cut K v a) :=
      lt_of_le_of_ne (hm.symm.trans_le (hk.cut_mono v ha.le)) (fun h =>
        ha.ne (hm.unique h.symm hk hv))
    filter_upwards [(hc a).tendsto.eventually_const_lt hs,eventually_ne_nhds hv] with w hw hw'
    exact lt_of_not_ge (fun h => hw.not_ge ((hk.cut_mono w h).trans_eq (hk.is_median hw')))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end

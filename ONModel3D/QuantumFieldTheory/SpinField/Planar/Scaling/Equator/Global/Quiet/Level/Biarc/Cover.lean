module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Change
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! A short time interval works for all endpoint distances. Throughout
it the transported area covers the prescribed curvature pairs, and the
terminal curvatures have bounded density on a fixed box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Set Real MeasureTheory
open scoped ENNReal

structure Duration (l : ℝ) : Prop where
  size : l ∈ small
  pos : 0 < l
  control : ∀ w ∈ small, ∀ t ∈ Icc 0 l,
    LipschitzOnWith 2 (pair w t) launch ∧
    ∀ p ∈ launch, ∀ q ∈ launch, dist p q ≤ 2 * dist (pair w t p) (pair w t q)

theorem duration : ∃ l, Duration l := by
  obtain ⟨l,hs,hp,h⟩ := uniform_time
  exact ⟨l,hs,hp,h⟩

variable {p : ℝ × ℝ} {w t l : ℝ}

theorem Duration.time (hl : Duration l) (ht : t ∈ Icc 0 l) : t ∈ small :=
  ⟨ht.1,ht.2.trans hl.size.2⟩

private theorem start (hp : p ∈ core) (ht : t ∈ small)
    {b : ℝ} (hb : b ∈ Icc (p.2-2*t) p.2) : (p.1-t,b) ∈ launch := by
  have he := abs_sub_abs_le_abs_sub (p.1-p.2) (p.1-t-b)
  have hf : |(p.1-p.2) - (p.1-t-b)| ≤ t :=
    abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  refine ⟨?_,?_,?_⟩
  · exact abs_le.mpr ⟨by linarith only [(abs_le.mp hp.1).1,ht.2],
      by linarith only [(abs_le.mp hp.1).2,ht.1]⟩
  · exact abs_le.mpr ⟨by linarith only [(abs_le.mp hp.2.1).1,hb.1,ht.2],
      by linarith only [(abs_le.mp hp.2.1).2,hb.2]⟩
  change 1/4 ≤ |p.1-t-b|
  linarith only [he,hf,hp.2.2,ht.2]

theorem Duration.cover (hl : Duration l) (hw : w ∈ small) (ht : t ∈ Icc 0 l) :
    core ⊆ pair w t '' launch := by
  intro p hp
  have hs := hl.time ht
  have he : p.2-2*t ≤ p.2 := sub_le_self _ (mul_nonneg zero_le_two ht.1)
  have hm : MapsTo (fun b => (p.1-t,b)) (Icc (p.2-2*t) p.2) launch :=
    fun _ hb => start hp hs hb
  have hc : ContinuousOn (fun b => (pair w t (p.1-t,b)).2) (Icc (p.2-2*t) p.2) :=
    ((hl.control w hw t ht).1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hm).snd
  have h₁ := (clock_bounds (hm (left_mem_Icc.mpr he)) hw hs).2
  have h₂ := (clock_bounds (hm (right_mem_Icc.mpr he)) hw hs).1
  have hx : p.2 ∈ Icc (pair w t (p.1-t,p.2-2*t)).2 (pair w t (p.1-t,p.2)).2 := by
    change p.2-2*t+clock _ w t ≤ p.2 ∧ p.2 ≤ p.2+clock _ w t
    exact ⟨by linarith only [h₁],by linarith only [h₂,ht.1]⟩
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc he hc hx
  exact ⟨_,hm hb,Prod.ext (sub_add_cancel _ _) hb'⟩

def box := Icc (-11:ℝ) 11 ×ˢ Icc (-11:ℝ) 11

theorem Duration.upper (hl : Duration l) (hw : w ∈ small) (ht : t ∈ Icc 0 l) :
    (volume.restrict launch).map (pair w t) ≤ (2:ℝ≥0∞)^2 • volume.restrict box := by
  obtain ⟨hu,hd⟩ := hl.control w hw t ht
  have hi : InjOn (pair w t) launch := by
    intro p hp q hq he
    have h := hd p hp q hq
    rw [he,dist_self,mul_zero] at h
    exact dist_le_zero.mp h
  let g := Function.invFunOn (pair w t) launch
  have hg : LeftInvOn g (pair w t) launch := hi.leftInvOn_invFunOn
  have hk : LipschitzOnWith 2 g (pair w t '' launch) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    rw [hg hp,hg hq]
    simpa using hd p hp q hq
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.map_apply_of_aemeasurable (hu.continuousOn.aemeasurable
    compact_launch.measurableSet) hA,Measure.restrict_apply' compact_launch.measurableSet,
    smul_apply,smul_eq_mul,Measure.restrict_apply hA]
  let S := A ∩ (pair w t '' launch)
  have h₁ : pair w t ⁻¹' A ∩ launch ⊆ g '' S :=
    fun p hp => ⟨pair w t p,⟨hp.1,mem_image_of_mem _ hp.2⟩,hg hp.2⟩
  have h₂ : S ⊆ A ∩ box := by
    rintro _ ⟨hx,p,hp,rfl⟩
    obtain ⟨ha,hb⟩ := pair_bounds hp hw (hl.time ht)
    exact ⟨hx,abs_le.mp ha,abs_le.mp hb⟩
  have h := (hk.mono (show S ⊆ pair w t '' launch from inter_subset_right)).hausdorffMeasure_image_le
    (d := 2) zero_le_two
  simp only [hausdorffMeasure_prod_real,ENNReal.rpow_two,ENNReal.coe_ofNat] at h
  exact (measure_mono h₁).trans (h.trans (mul_le_mul_of_nonneg_left (measure_mono h₂) bot_le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end

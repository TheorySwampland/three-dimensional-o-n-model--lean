module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.Map

/-! Every finite sound input can be moved by a sufficiently small period dilation to the single site at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Slot (shrinkBy)
open Room (tag Proper)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {a b : Spacing} {n m : ℕ} {A B K : ℝ}

open Filter Acceleration.Start
open scoped Topology

theorem finer_power (F : Frame κ) (n : ℕ) : (F.finer n).val = F.period^(-(n:ℤ)) := by
  rw [zpow_neg,zpow_natCast]
  rfl

theorem tiny (F : Frame κ) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, (F.finer n).val*x < 1 := by
  have ht : Tendsto (fun n => (F.finer n).val) atTop (𝓝 0) := by
    simpa only [Frame.finer,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr F.period_pos.le) (inv_lt_one_of_one_lt₀ F.period_gt)
  have he := ht.mul_const x
  rw [zero_mul] at he
  exact he.eventually_lt_const one_pos

theorem registered (hw : Proper F w) (q : Flow.Sphere) :
    ∀ᶠ n in atTop, Passage.Registered F 1 0 {0} (shrinkBy (F.finer n) w) (ball (F.finer n) q) := by
  have hs := tiny F (‖q.1‖ + F.protect*q.2.val)
  have ht : ∀ᶠ n in atTop, ∀ i, (F.finer n).val *
      (‖(w.2 i).center‖ + F.protect * (w.2 i).last F.ratio.val) < 1 :=
    eventually_all.mpr fun i => tiny F _
  filter_upwards [hs,ht] with n hn hi
  have hv := proper (finer_power F n) hw
  refine ⟨⟨hv.legal,hv.tuned,fun i => ⟨0,mem_singleton_self _,?_⟩⟩,0,mem_singleton_self _,?_⟩
  · rw [zero_smul,sub_zero]
    change ‖((w.2 i).scale (F.finer n)).center‖ +
      F.protect * ((w.2 i).scale (F.finer n)).last F.ratio.val < 1
    rw [Item.center_scale,Item.last_scale,norm_smul_of_nonneg (F.finer n).property.le,
      mul_left_comm F.protect,← mul_add]
    exact hi i
  simp only [Passage.Kept,zero_smul,sub_zero,center,length,
    norm_smul_of_nonneg (F.finer n).property.le,mul_left_comm F.protect,← mul_add]
  exact hn

theorem site (hp : Slot.Placement F (1/3)) (hf : Fit F) (ha : Room.Ample F T K)
    (hw : Room.SoundAt F T K (w,q)) (he : Room.Entry F.protect F.ratio.val q (F.finer T.finer) w) :
    ∀ᶠ n in atTop, Passage.SiteInput F T K 1 0 {0}
      (shrinkBy (F.finer n) w) (ball (F.finer n) q) := by
  filter_upwards [registered hw.proper q] with n hreg
  have ht := entry (F.finer n) he
  refine ⟨hreg,ha.soundAt hf hp ?_ hreg.1.2.1 ht,ht⟩
  obtain ⟨k,hk⟩ := hw.power
  refine ⟨-(n:ℤ)+k,?_⟩
  rw [length,finer_power,hk,zpow_add₀ F.period_pos.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing.Confined
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Result

/-! Compare the two bounds for one finite experiment. All short intervals and the first crossing use the same free graph and the same word weights as the long retention estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height

open Filter MeasureTheory Budget Threshold Crossing Experiment
open Critical (Spacing slidingConstant slidingConstant_pos)
open scoped ENNReal Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2}

theorem contradiction (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hlong : ∀ᶠ K : ℝ in atTop, Long.Retention ν K) : False := by
  obtain ⟨_,_,_,ho⟩ := records_of_vanishing hν hF hW
  obtain ⟨M,V,c,hM,hc,hc₁,h⟩ := Short.uniform hν hF hW
  obtain ⟨K,hK,hret⟩ := ((eventually_ge_atTop ((M:ℝ)+1)).and hlong).exists
  have hK' : 1 ≤ K := le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) M]) hK
  obtain ⟨D,hD⟩ := exists_nat_ge (K+2)
  have hD' : 2 ≤ D := by exact_mod_cast (show (2:ℝ) ≤ D by linarith only [hD,hK'])
  obtain ⟨L,d,hL,hd,hl⟩ := confined_lower hν hD'
  have hg := growth_dyadicLog (boxSum_pos hν) slidingConstant_pos (fun _ _ => boxSum_scale hν)
  refine contradiction_of_ennreal (D := 12) (boxSum_pos hν) hg ho hc hc₁ ?_
  filter_upwards [h K 3 hK (by norm_num),hret D L hD hL,eventually_gt_atTop 0] with k₀ hsh hk hk₀
  filter_upwards [hk] with η hη
  filter_upwards [hη,eventually_lt_nhds (by norm_num : (0:ℝ)<1) |>.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))] with τ ht hτ
  obtain ⟨δ,J,hδ,hsm,hstep⟩ := ht
  refine ⟨δ,J,?_⟩
  filter_upwards [hstep,eventually_gt_atTop 0] with k he hk'
  obtain ⟨I,W,hb⟩ := he
  have hs := slidingConstant_pos
  have hp := NearLeg.factor_pos
  refine ⟨I,max V W,slidingConstant * (↑(L+1+D:ℕ):ℝ)^2,expense d,
    by positivity,by unfold expense; positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop 3] with N hn hN
  intro hr l ha
  obtain ⟨Λ,⟨a,b,hea,heb,hconf⟩,hΩ,hv⟩ :=
    ((hl N hN hr).and ((Local.room L N M).and (hn hr l ha))).exists
  have ht' : 1/2 ≤ 1-τ/2 := by linarith only [hτ]
  obtain ⟨hdec,hu,hin,hout⟩ := endpoints hν (by omega) hD' hea heb hd hconf ha hk₀ hk'
    hδ (hsm.trans (by norm_num)) (le_trans (by norm_num) hK') (le_refl 3) law
    ((show (0:ℝ) ≤ 1/2 by norm_num).trans ht')
  refine ⟨retained law a L (2^N) (1-τ/2) K 3 δ k₀ k l,Wave.U δ k₀ l,
    hdec,hu,hin,hout,le_rfl,?_,?_⟩
  · intro i hi _ hvi hh
    exact hsh ha hk' ht' hδ hsm hΩ hD hea i hi ((le_max_left ..).trans hvi) hh
  · intro i hi hit hvi hh
    exact hv a hea i hi hit ((le_max_right ..).trans hvi) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
end

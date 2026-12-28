module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Single
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer.Choose
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale.First

/-! Three-scale growth of the ordinary clock.

The separation exponent and the window enlargement are chosen
before the load. At a given triple we choose a single interior
accuracy, so every entrance law on every sufficiently large periodic
graph can use the same estimates on the initial frame. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open Filter NonGaussian
open Threshold (free_at_chi)
open Twist.Row.Region.Interval (quotient)

private theorem choose_moment {ρ : ℝ} (hr : ρ < 3) :
    ∃ N : ℕ, 18 ≤ N ∧ 3/(N:ℝ) < 3-ρ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 18 (3/(3-ρ)))
  have hn : (18:ℝ) < N := (le_max_left ..).trans_lt hN
  have hg := (div_lt_iff₀ (sub_pos.mpr hr)).mp ((le_max_right ..).trans_lt hN)
  refine ⟨N,by exact_mod_cast hn.le,?_⟩
  rw [div_lt_iff₀ (by linarith only [hn]),mul_comm]
  exact hg

theorem growth {p C₀ : ℝ} (hp : 1 < p) (hp' : p < 2) (hC : 0 < C₀) :
    Growth p C₀ := by
  obtain ⟨ρ,hρ,hr⟩ := exists_between (by linarith only [hp] : 4-p < 3)
  have hx : 0 ≤ ρ := by linarith only [hp',hρ]
  obtain ⟨N,hN,hg⟩ := choose_moment hr
  have hn : 1 ≤ N := by omega
  obtain ⟨A,hA,hrc⟩ := Scale.record hp hp' hρ hr hC
  obtain ⟨F,hF,hm⟩ := Moment.estimate free_at_chi hx hr hn
  obtain ⟨γ,W,κ,C,t₀,hγ,hW,hκ,hc,hs⟩ := layers hA hF hx hr hn hg
  obtain ⟨Z,hZ,t₁,hz⟩ := Scale.first hp hp' hρ hr hC hA hF hN
  obtain ⟨G,hG,hu⟩ := unit_growth hp hp' hC
  obtain ⟨B,hB,hb⟩ := Layer.choose hκ
  obtain ⟨L,hL,hl⟩ := Chart.prepare hp.le hC
  refine ⟨B,L,hB,hL,?_⟩
  intro l hll U hU
  obtain ⟨W',hW',hw⟩ := hl l hll
  obtain ⟨D,hD,K₀,hK₀,hd⟩ := hb t₀ U hU Z hZ.le W' hW' G hG C hc.le
  refine ⟨D,hD,max K₀ (2^t₁),hK₀.trans (le_max_left ..),?_⟩
  intro i j k hij hjk hK hgap hrel hi hj hk
  obtain ⟨hK',ht⟩ := max_le_iff.mp hK
  rw [quotient hjk] at ht
  have hstep := (pow_le_pow_iff_right₀ one_lt_two).mp ht
  obtain ⟨δ,hδ,hacc⟩ := hm k
  filter_upwards [hw k hk δ hδ] with P hP o q hq y _
  let S := Chart.arrival o q y
  obtain ⟨hi',hc',hs',he,hf,hw'⟩ := hP o q hq y
  have h : Ready S ρ A F N k :=
    ⟨hq.1,hq.2.1,hi',hc',hs',hf,rfl,⟨δ,he⟩,hrc k hk,
      hacc S hq.1 hq.2.1 hi' hc' hf he rfl,hF⟩
  obtain ⟨hs₁,hs₂⟩ := hs k h
  exact hd i j k o q y hij hjk hK' hgap (hu j k hjk hj)
    hs₁ hs₂ rfl hγ hW hq.1 h.row_le hw' (hz i j k hij hjk hstep hi hj hk hrel h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

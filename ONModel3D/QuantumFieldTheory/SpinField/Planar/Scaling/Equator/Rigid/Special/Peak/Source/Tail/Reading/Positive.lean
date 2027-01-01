module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Reading.Single
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reinsert the small field near the remote pole along a positive segment. The perturbation has size R to the power minus seventeen quarters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


def dose (R : ℝ) := R^(-(17/4:ℝ))

theorem change_price (hε : ε ∈ Ioc (0:ℝ) (1/1000)) (C : ℝ) :
    ∀ᶠ R : ℝ in atTop,
      C*R^(3*ε)/(R^(-ε))^2*(2*dose R) + 2*R^(-(20:ℝ)) + R^(-4-12*ε) ≤ R^(-4-10*ε) := by
  have hh := hε.2
  have hm := hε.1
  filter_upwards [absorb (show 5*ε-17/4 < -4-10*ε by linarith only [hh]) (6*C),
    absorb (show -(20:ℝ) < -4-10*ε by linarith only [hh]) 6,
    absorb (show -4-12*ε < -4-10*ε by linarith only [hm]) 3,
    eventually_gt_atTop (0:ℝ)] with R h₁ h₂ h₃ hR
  have he : C*R^(3*ε)/(R^(-ε))^2*(2*dose R) = 2*C*R^(5*ε-17/4) := by
    have he' : R^(5*ε-17/4) = R^(3*ε)/(R^(-ε))^2*dose R := by
      rw [dose,← rpow_mul_natCast hR.le,← rpow_sub hR,← rpow_add hR]
      push_cast
      congr 1
      ring
    rw [he']
    ring
  rw [he]
  linarith only [h₁,h₂,h₃]

theorem positive (hε : ε ∈ Ioc (0:ℝ) (1/1000)) (A : ℝ) :
    ∀ᶠ R : ℝ in atTop,
    ∀ {F : Frame} {B : ℝ} {S : Schedule F.ν B} {a l q x b u v : ℝ} {z : Site}
      {f g ω : Point 2 → ℝ}, Short S b ε A R →
      Window F S.P f g S.M → R^(-A) ∈ Icc l b →
      (∀ t ∈ Icc (0:ℝ) 1, Line F S a l q x b u v z (affine f g t) 0 ω) →
      |F.pair u v z f ω/a^2| * S.M^2 ≤ R^(-4-12*ε) →
      |F.pair u v z (affine f g (dose R)) ω / a^2| ≤ R^(-4-10*ε) := by
  obtain ⟨n,hn,hk⟩ := choose_degree hε.1 A
  obtain ⟨C,_,hc⟩ := forward hn
  filter_upwards [change_price hε C,
    (tendsto_rpow_neg_atTop hε.1).eventually_le_const (by norm_num : (0:ℝ)<1/2),
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<17/4)).eventually_le_const
      (by norm_num : (0:ℝ)<1/8)] with R hp hh hd
  intro F B S a l q x b u v z f g ω hs hw hr hl he
  have hR := zero_lt_one.trans_le hs.big
  have hl₀ : Line F S a l q x b u v z f 0 ω := by simpa [affine] using hl 0 (by norm_num)
  have hm := hl₀.segment.mass 0 (by norm_num)
  simp only [affine,zero_smul,add_zero] at hm
  have h₀ := zero_le_one.trans (Frame.mass_one S.P.free hw.smooth hw.base.toCompactSource hw.base.nonneg)
  have hu : |Expansion.weighted F a u v z f g ω 0 0| ≤ R^(-4-12*ε) := by
    simp only [Expansion.weighted,Expansion.response,zero_div,affine,zero_smul,add_zero,sub_zero,abs_mul,
      abs_of_nonneg (sq_nonneg (F.mass f))]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hm 2) (abs_nonneg _)).trans he
  have hf := (cut_series hl₀ hw hr).mono (hs.series_le hs.localSeries)
  have hi : R^(-(20:ℝ)) ≤ R^(3*ε) :=
    rpow_le_rpow_of_exponent_le hs.big (by linarith only [hε.1])
  have hd' : 2*dose R ∈ Icc (0:ℝ) (1/4) :=
    ⟨by unfold dose; positivity,by unfold dose; linarith only [hd]⟩
  have hj := hc ⟨by positivity,hh⟩ (by positivity) (by positivity)
    ((hk R hs.big).trans hi) hi hf (Y := Expansion.weighted F a u v z f g ω 0)
    (fun t ht => charged (t := t) (f := f) (g := g) hs hr (hl _ ⟨by linarith only [ht.1],by linarith only [ht.2]⟩))
    _ hd'
  have hv := pair_of_weight (t := 2*dose R) (f := f) (g := g)
    (hl _ ⟨by linarith only [hd'.1],by linarith only [hd'.2]⟩)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hv
  exact hv.trans (le_trans (le_trans (sub_le_iff_le_add.mp
    ((abs_sub_abs_le_abs_sub ..).trans hj)) (add_le_add le_rfl hu)) hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end

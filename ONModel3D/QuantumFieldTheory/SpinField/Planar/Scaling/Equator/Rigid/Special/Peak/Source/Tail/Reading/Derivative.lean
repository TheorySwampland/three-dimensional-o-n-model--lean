module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Reading.Choice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subtract the post at the comparison aperture before summing the derivative estimates. Only this short remainder needs a multiscale bound. -/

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

open Expansion (Estimate Taylor)

theorem remainder (hκ : 0 < κ) :
    ∃ D ≥ (1:ℝ), ∀ {l b K : ℝ} {X : ℝ → ℝ} {Y : ℝ → ℝ → ℝ},
      0 < l → l ≤ b → b ≤ 1 → 1 ≤ K →
      Series (K*l^(-(14:ℝ))) X →
      (∀ r ∈ Icc l b, Series (K*r^(-(14:ℝ))) (Y r)) →
      (∀ r ∈ Icc l b, ∀ t : ℝ, |t| ≤ 1/2 → |Y r t-X t| ≤ K*r^κ) →
      Estimate (D*K*b^(κ/2)) (fun t => X t - Y b t) := by
  obtain ⟨C,hC,h⟩ := Expansion.dyadic hκ (by norm_num : (0:ℝ) < 14)
  refine ⟨2*C,by linarith only [hC],?_⟩
  intro l b K X Y hl hb hu hk hx hy ht
  have hm := hy b (right_mem_Icc.mpr hb)
  have he {r : ℝ} {Z : ℝ → ℝ} (hr : r ∈ Icc l b) (hz : Series (K*r^(-(14:ℝ))) Z) :
      Series (2*K*r^(-(14:ℝ))) (fun t => Z t-Y b t) := by
    refine (hz.sub hm).mono ?_
    rw [two_mul,add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (hl.trans_le hr.1) hr.2 (by norm_num)) (zero_le_one.trans hk))
  rw [show 2*C*K = C*(2*K) by ring]
  refine h hl hb hu (by linarith only [hk]) (fun r hr => he hr (hy r hr))
    (he (left_mem_Icc.mpr hb) hx) ?_ ?_
  · intro r hr t ht'
    rw [sub_sub_sub_cancel_right]
    exact (ht r hr t ht').trans (mul_le_mul_of_nonneg_right (by linarith only [hk])
      (rpow_nonneg (hl.trans_le hr.1).le _))
  intro t ht'
  rw [abs_sub_comm]
  exact (ht _ (right_mem_Icc.mpr hb) t ht').trans
    (mul_le_mul_of_nonneg_right (by linarith only [hk]) (rpow_nonneg (hl.trans_le hb).le _))


theorem post_estimate (hε : ε ∈ Ioc (0:ℝ) (1/1000)) (A : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ {X : ℝ → ℝ},
      Series (R^(1+14*A)) X →
      (∀ t : ℝ, |t| ≤ 1/2 → |X t| ≤ 2*R^(-4-8*ε)) →
      Estimate (R^(-4-5*ε)) X := by
  obtain ⟨n,hn,hk⟩ := choose_degree hε.1 A
  obtain ⟨C,hC,hc⟩ := Expansion.interpolation hn
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_neg_atTop hε.1).eventually_le_const (by norm_num : (0:ℝ)<1/2),
    absorb (show -4-6*ε < -4-5*ε by linarith only [hε.1]) (3*C)] with R hR hh ht
  intro X hx he
  have hr := zero_lt_one.trans_le hR
  obtain ⟨hd,hf⟩ := hc (rpow_pos_of_pos hr (-ε)) hh hx.nonneg (by positivity) hx he
  have hz := (hk R hR).trans (rpow_le_rpow_of_exponent_le hR
    (by linarith only [hε.2] : -(20:ℝ) ≤ -4-8*ε))
  have hi : C*(2*R^(-4-8*ε)+R^(1+14*A)*(R^(-ε))^n)/(R^(-ε))^2 ≤ R^(-4-5*ε) := by
    apply le_trans _ ht
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz) (zero_le_one.trans hC)) (sq_nonneg _)) ?_
    rw [show -4-6*ε = (-4-8*ε)-(-ε)*((2:ℕ):ℝ) by push_cast; ring,
      rpow_sub hr (-4-8*ε),rpow_mul_natCast hr.le]
    exact le_of_eq (by ring)
  have hh' : (R^(-ε))^2 ≤ R^(-ε) := by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) (by linarith only [hh])
  exact ⟨hd.trans ((div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < (R^(-ε))^2) hh').trans hi),fun t h => (hf t h).trans
        (mul_le_mul_of_nonneg_right hi (sq_nonneg _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end

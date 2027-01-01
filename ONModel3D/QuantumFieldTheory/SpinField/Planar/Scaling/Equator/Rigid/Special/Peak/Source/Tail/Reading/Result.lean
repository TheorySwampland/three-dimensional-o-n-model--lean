module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Reading.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Reading.Positive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differentiate the actual normalized pair. The denominator is uniformly positive along the segment and its variation costs a fixed factor. -/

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


open Expansion (Taylor price)

theorem differentiate (hκ : 0 < κ) (hA : 30 ≤ A*κ)
    (hε : ε ∈ Ioc (0:ℝ) (1/1000)) (M : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ {F : Frame} {B : ℝ} {S : Schedule F.ν B}
    {a l q x b u v : ℝ} {z : Site} {f g ω : Point 2 → ℝ},
    S.σ/2 = κ → S.M = M → Short S b ε A R → R^(-A) ∈ Icc l b →
    Line F S a l q x b u v z f g ω →
    (∀ t : ℝ, |t| ≤ 1/2 → |Expansion.response F a u v z f g ω t| ≤ R^(-4-10*ε)) →
    |deriv (Expansion.response F a u v z f g ω) 0| ≤ R^(-4-4*ε) := by
  have h₁ : -4-10*ε < -4-8*ε := by linarith only [hε.1]
  have h₂ : -4-5*ε < -4-4*ε := by linarith only [hε.1]
  filter_upwards [estimate hκ hA hε,absorb h₁ (M^2),absorb h₂ (price 2 (2*(M+M)))]
    with R he hm hp
  intro F B S a l q x b u v z f g ω hσ hM hs hr hl hy
  subst M κ
  have hR := zero_lt_one.trans_le hs.big
  let X := Expansion.weighted F a u v z f g ω 0
  let Y := adjusted F a u v z f g ω 0
  have hv {r} (h : r ∈ Icc l b) :=
    (hl.adjusted_series h (D := 0) (V := 0) (by simp)).mono
      (mul_le_mul_of_nonneg_right hs.series
        (rpow_nonneg (hl.ready.positive.le.trans h.1) (-(14:ℝ))))
  have hz := (hl.weighted_series (D := 0) (V := 0) (by simp)).mono (mul_le_mul_of_nonneg_right
    hs.series (rpow_nonneg hl.ready.positive.le (-(14:ℝ))))
  have hn (t : ℝ) (ht : |t| ≤ 1/2) : 1 ≤ F.mass (affine f g (t/2)) := by
    have hi := hl.segment.positive _ (Expansion.half_mem ht)
    exact Frame.mass_one S.P.free hl.ready.smooth hi.toCompactSource hi.nonneg
  have hw (t : ℝ) (ht : |t| ≤ 1/2) : |X t| ≤ R^(-4-8*ε) := by
    unfold X; rw [Expansion.weighted,sub_zero,abs_mul,
      abs_of_nonneg (sq_nonneg (F.mass _))]
    rw [mul_comm] at hm
    exact (mul_le_mul (hy t ht) (pow_le_pow_left₀ (zero_le_one.trans (hn t ht))
      (hl.segment.mass _ (Expansion.half_mem ht)) 2) (sq_nonneg _) (by positivity)).trans hm
  have hx : Taylor (2*R^(-4-5*ε)) X := by
    refine he hl.ready.positive hr.1 hz (Y := Y)
      (fun r h => hv ⟨h.1,h.2.trans hr.2⟩) ?_ hw
    intro r h t ht
    exact (hl.error ⟨h.1,h.2.trans hr.2⟩ ht le_rfl 0).trans
      (mul_le_mul_of_nonneg_right hs.residual (rpow_nonneg (hl.ready.positive.le.trans h.1) _))
  have hx₀ := (hw 0 (by norm_num)).trans ((rpow_le_rpow_of_exponent_le hs.big
    (show -4-8*ε ≤ -4-5*ε by linarith only [hε.1])).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)))
  have hh := hx.div (hl.segment.mass_series S.P.wall).narrow.taylor hn hx₀
  have hi := hh.congr (Z := Expansion.response F a u v z f g ω) (by
    intro t ht
    simp only [X,Expansion.weighted,sub_zero]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (zero_lt_one.trans_le (hn _ ht)).ne'))
  exact hi.2.1.trans (le_trans (le_of_eq (by unfold price; ring)) hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end

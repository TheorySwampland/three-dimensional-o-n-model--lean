module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The wall at aperture b charges four inverse powers of b
for each mark and five for an error with a shrinking factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid)
open Critical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame}
    {a l r v d B C q x D σ b H K : ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {f ω : Point 2 → ℝ} {z : Site}

def change (P : Pricing ν B) (T : Rate ν) (C K H σ : ℝ) :=
  2*|Short.fee P T C K H σ|

theorem change_le (P : Pricing ν B) (T : Rate ν) (C K H : ℝ)
    (hσ : σ ∈ Ioc (0:ℝ) 1) (hd : d ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc 0 d) (hr : 0 < r) :
    Cloud.diffCost P T C K H σ d * (r/d)^(σ/2) ≤
      change P T C K H σ * b^(-(5:ℝ)) * r^(σ/2) := by
  have hp := hb.1
  have he := hd.1
  have hu := hb.2.trans hd.2
  have h₁ : Cloud.wall d ≤ 2*b^(-(4:ℝ)) := by
    unfold Cloud.wall
    rw [two_mul]
    exact add_le_add (rpow_le_rpow_of_nonpos hp hb.2 (by norm_num))
      (one_le_rpow_of_pos_of_le_one_of_nonpos hp hu (by norm_num))
  have h₂ : (r/d)^(σ/2) ≤ r^(σ/2)*b^(-(1:ℝ)) := by
    rw [div_rpow hr.le he.le,div_eq_mul_inv,← rpow_neg he.le]
    exact mul_le_mul_of_nonneg_left
      ((rpow_le_rpow_of_nonpos hp hb.2 (by linarith only [hσ.1])).trans
        (rpow_le_rpow_of_exponent_ge hp hu (by linarith only [hσ.2]))) (rpow_pos_of_pos hr _).le
  rw [Cloud.diffCost,change]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) h₂
    (by positivity) (by positivity)).trans_eq ?_
  rw [show b^(-(5:ℝ)) = b^(-(4:ℝ))*b^(-(1:ℝ)) by rw [← rpow_add hp]; norm_num]
  ring

def errorCost (P : Pricing ν B) (T : Rate ν) (C K H σ D : ℝ) :=
  change P T C K H σ + opening P D

theorem comparison (h : Cloud.Slice F C a q x l) (hp : F.Ready P l)
    (hd : T.margin*b = d) (hs : 8*d ≤ 1) (hσ : σ ∈ Ioc 0 T.E.α)
    (hr : q ≤ σ/2) (hk : Edge K) (hK : 0 < K) (hf : PositiveSource f B)
    (hH : 0 ≤ H) (hh : Cloud.Regular f (F.position z) σ H b)
    (hc : |F.correction 1 z ω/a| ≤ D) (hv : v ∈ Icc l b) :
    let Q := counter T C D
    Paid (F.region z d) (F.site f) (actual F a v z ω f)
      (wallCharge P T C K H σ Q * b^(-(4:ℝ))) ∧
    ∀ r ∈ Icc l b, Paid (F.region z d) (F.site f)
      (actual F a v z ω f - corrected F a (max v r) r z ω f)
      (errorCost P T C K H σ Q * b^(-(5:ℝ)) * r^(σ/2)) := by
  intro Q
  have hQ : 0 ≤ Q := counter_nonneg ..
  have hb := (hp.positive.trans_le hv.1).trans_le hv.2
  have hb' : b ≤ d := (le_mul_of_one_le_left hb.le
    (by linarith only [T.margin_ge] : 1 ≤ T.margin)).trans_eq hd
  have hd' : d ∈ Ioc (0:ℝ) 1 := ⟨hb.trans_le hb',by linarith only [hs]⟩
  have hu := hb'.trans hd'.2
  have he : Cloud.Prepared P F l := ⟨rfl,hp.time,hp.smooth,hp.fine,hp.room,hp.small⟩
  obtain ⟨h₁,h₂⟩ := h.leg he hu hd hs hσ hr hk hK hf hH hh
    (counter_le h hc ⟨hv.1.trans hv.2,le_rfl⟩ hu T) hv
  refine ⟨h₁.mono (full_le P T C K H σ hQ hd' ⟨hb,hb'⟩),fun r hᵣ => ?_⟩
  have h₃ := hp.positive.trans_le hᵣ.1
  have h₄ := hᵣ.2.trans hb'
  have h₅ := max_le hv.2 hᵣ.2
  have hσ' : σ ≤ 1 := by linarith only [hσ.2,T.E.test.small]
  have h₆ := point_error (hp.extend hᵣ.1 (by linarith only [h₄,hs])) h₄ hf hσ' hQ
    (counter_le h hc ⟨hᵣ.1,le_max_right v r⟩ (h₅.trans hu) T)
  have h₇ : Paid (F.region z d) (F.site f)
      (actual F a v z ω f - actual F a (max v r) z ω f)
      (change P T C K H σ * b^(-(5:ℝ)) * r^(σ/2)) := by
    rcases le_total v r with hr'|hr'
    · rw [max_eq_right hr']
      exact (h₂ r ⟨hr',hᵣ.2⟩).mono (change_le P T C K H ⟨hσ.1,hσ'⟩ hd' ⟨hb,hb'⟩ h₃)
    rw [max_eq_left hr',sub_self]
    exact (Paid.zero ..).mono (by unfold change; positivity)
  refine (h₇.trans h₆).mono ?_
  rw [errorCost,add_mul,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hQ ((hf.range 0).1.trans (hf.range 0).2))
      (add_pos P.opening_pos P.crossing_pos).le)
      (one_le_rpow_of_pos_of_le_one_of_nonpos hb hu (by norm_num))) (rpow_pos_of_pos h₃ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end

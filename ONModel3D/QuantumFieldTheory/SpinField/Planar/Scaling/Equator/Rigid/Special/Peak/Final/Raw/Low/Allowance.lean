module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Weight
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two outer estimates have complementary dependence on the
radius and on the common ceiling for the inverse curvatures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}


variable {s τ Y Z k a H D C J K ε A A' : ℝ} {m : ℕ}
open Raw.Radial (Variables speed length amount reserve budget)
open Raw.Radial.Data (rate decay)

variable {q r L W : ℝ}

theorem polynomial (hl : 1 ≤ L) (C : ℝ) : budget L C ≤ budget 1 C * L^14 := by
  unfold budget
  have h₁ := one_le_pow₀ hl (n := 14)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 6 ≤ 14))
    (by positivity : 0 ≤ (2:ℝ)^C)
  linarith only [h₁,h₂]

def feeTotal (C K : ℝ) := K*C*(exp 1+1)*((10^22:ℝ)^(1/8:ℝ))

def feeRate (C K : ℝ) := feeTotal C K*(10^20)^3*budget 1 C

theorem feeTotal_pos (hc : 1 ≤ C) (hk : 1 ≤ K) : 0 < feeTotal C K := by
  have := zero_lt_one.trans_le hc
  have := zero_lt_one.trans_le hk
  unfold feeTotal
  positivity

theorem feeRate_pos (hc : 1 ≤ C) (hk : 1 ≤ K) : 0 < feeRate C K :=
  mul_pos (mul_pos (feeTotal_pos hc hk) (by norm_num)) (Radial.budget_pos ..)

theorem total_eq (hp : 0 < s) (hs : s ≤ 1) (C K a : ℝ) :
    Radial.total s C K a = feeTotal C K*a^2*Profile.span s^C := by
  unfold Radial.total feeTotal
  rw [width_one hp hs]
  ring

theorem rate_le (hp : 0 < s) (hs : s ≤ 1) (hc : 1 ≤ C) (hk : 1 ≤ K) (a : ℝ) :
    rate s C K a ≤ feeRate C K*a^2*Profile.span s^(C+14) := by
  have hl := Profile.span_one hp
  have hi := zero_lt_one.trans_le hl
  have hh := feeTotal_pos hc hk
  rw [Data.rate,total_eq hp hs]
  refine (mul_le_mul_of_nonneg_left (polynomial hl C) (by positivity)).trans_eq ?_
  rw [rpow_add hi,show (14:ℝ) = ((14:ℕ):ℝ) by norm_num,rpow_natCast]
  unfold feeRate
  ring

structure Remote (d : Data) (C K ε a R ℓ : ℝ) (m : ℕ) : Prop where
  valid : d.Valid
  ready : d.ready C K ε a m
  coefficient : 1 ≤ C
  constant : 1 ≤ K
  positive : 0 < ε
  upper : d.s ≤ 1
  radius : 20 ≤ R
  cutoff : 0 < ℓ
  outer : ℓ ≤ 10^7*R
  length : ℓ ≤ Profile.span d.s

theorem outer_estimate :
    ∃ D > (0:ℝ), ∀ {d : Data} {C K ε a R ℓ : ℝ} {m}, Remote d C K ε a R ℓ m →
      |d.band R| ≤ D*feeTotal C K*multiplier C m*a^2*
        (Profile.span d.s^C*R^(5+2*C)/ℓ^m) := by
  obtain ⟨D,hD,hd⟩ := band
  refine ⟨D,hD,?_⟩
  intro d C K ε a R ℓ m h
  have hr : 0 < R := lt_of_lt_of_le (by norm_num) h.radius
  have := multiplier_pos C m
  have := h.cutoff
  have he : 0 ≤ multiplier C m * R^(5+2*C)/ℓ^m := by positivity
  refine (hd h.valid h.coefficient h.constant h.ready hr he ?_).trans_eq ?_
  · intro u x e
    refine ⟨_,(shield_pos hr h.cutoff C m).le,
      shield_cost e h.upper h.outer h.cutoff h.length h.coefficient h.constant d.t d.h a ε m,
      angular e h.upper h.radius h.cutoff h.coefficient m⟩
  rw [total_eq h.valid.curve h.upper]
  ring

theorem distant_estimate :
    ∃ D > (0:ℝ), ∀ {d : Data} {C K ε a R ℓ : ℝ} {m}, Remote d C K ε a R ℓ m →
      |d.band R| ≤ D*feeRate C K*a^2*(Profile.span d.s^(C+14)*R^(-(1/4:ℝ))) := by
  obtain ⟨D,hD,hd⟩ := Data.estimate
  refine ⟨D,hD,?_⟩
  intro d C K ε a R ℓ m h
  have hr : 1 < R := lt_of_lt_of_le (by norm_num) h.radius
  have ht := zero_lt_one.trans hr
  have hh := hd h.valid h.coefficient h.constant h.positive h.ready R ht
  rw [length,width_one h.valid.curve h.upper,div_one,decay,ite_eq_right hr.not_ge] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (rate_le h.valid.curve h.upper h.coefficient h.constant a) hD.le)
      (by positivity : 0 ≤ R^(-(1/4:ℝ)))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end

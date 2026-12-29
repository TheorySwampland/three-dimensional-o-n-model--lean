module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! An exterior coefficient is pinned down by the entire profile of
free predictions. A uniformly positive response to the wired test
gives a uniform lower bound on this same coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical MeasureTheory StatisticalMechanics Filter
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay
open Thermal.Exclusion.Wall.Prediction (Pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open Selection.Observation.Estimate
open scoped Topology

variable {ν : State} {α C K H W W' b b' a₀ : ℝ} {l : ℕ} {X : Fin 2 → Observable}

theorem gain_zero (hα : 0 < α) (l : ℕ) :
    Tendsto (Single.gain α l) atTop (𝓝 0) := by
  unfold Single.gain
  simpa only [Real.zero_rpow hα.ne'] using
    (tendsto_const_div_atTop_nhds_zero_nat (l:ℝ)).rpow_const (Or.inr hα.le)

theorem unique_charge (a : Growth ν α C) (hH : 0 < H) (hp : Pin H)
    (hl : 1 ≤ l) (hf : IsBoundedObservable (X 0))
    (hx : ∀ R, l ≤ R → Single.Fit ν α X l R b W)
    (hy : ∀ R, l ≤ R → Single.Fit ν α X l R b' W') : b = b' := by
  have he := (gain_zero a.pos l).const_mul (40*C*H * (W'+W))
  rw [mul_zero] at he
  have hz : |b-b'| * leg ν l ≤ 0 := by
    refine ge_of_tendsto he ?_
    filter_upwards [eventually_ge_atTop l] with R hr
    have hr' := leg_pos a.free R
    have hl' := leg_pos a.free l
    apply le_of_mul_le_mul_right _ (div_pos hr' hl')
    rw [mul_assoc,mul_div_cancel₀ _ hl'.ne']
    have hc := a.constant_pos
    refine (Single.separation a hH hp (hl.trans hr) hf b b').trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add ((hy R hr).2 0) ((hx R hr).2 0))
      (by positivity : 0 ≤ 40*C*H)).trans_eq ?_
    unfold Single.price
    ring
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_left hz (leg_pos a.free _)))

theorem charge_floor (a : Growth ν α C) (hK : 0 < K) (hH : 0 < H) (hp : Pin H)
    (h₁ : ∀ l d, 1 ≤ l → l ≤ d → FirstRate ν 0 l d K)
    (hl : 1 ≤ l) (hf : VectorTest (box l) X) (ha : 0 < a₀)
    (hx : ∀ d, l ≤ d → 16*K^2*C ≤ (d:ℝ)/l →
      a₀ * (leg ν d / leg ν l) ≤ response betaChi (box d) X)
    (hu : ∀ R, l ≤ R → Single.Fit ν α X l R b W) :
    a₀ * leg ν 1 / K ≤ b * leg ν l := by
  have h₀ := leg_pos a.free 1
  have ht := ((gain_zero a.pos l).const_mul (K*H*W)).const_add
    (max 0 b * K * leg ν l / leg ν 1)
  rw [mul_zero,add_zero] at ht
  have hz : a₀ ≤ max 0 b * K * leg ν l / leg ν 1 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop l] with R hr
    have hr' := hl.trans hr
    have hr₀ : 0 < (R:ℝ) := Nat.cast_pos.mpr hr'
    obtain ⟨d,hd,hs⟩ := ((eventually_ge_atTop R).and
      ((tendsto_natCast_atTop_atTop.atTop_div_const hr₀).eventually_ge_atTop (16*K^2*C))).exists
    have hs' (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ R) : 16*K^2*C ≤ (d:ℝ)/i :=
      hs.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hi)
        (Nat.cast_le.mpr hir))
    have hh := response_fit a hK.le hH hp hr' hr hd hs (h₁ _ _ hr' hd) hf (hu R hr)
    have hg := spin_response a hK.le (hr'.trans hd) (by simpa using hs' 1 le_rfl hr')
      (h₁ _ _ le_rfl (hr'.trans hd))
    have h₃ := mul_le_mul (le_max_right 0 b) hg.2 hg.1 (le_max_left 0 b)
    have hd' := leg_pos a.free d
    have hl' := leg_pos a.free l
    apply le_of_mul_le_mul_right _ (div_pos hd' hl')
    rw [add_mul,show max 0 b * K * leg ν l / leg ν 1 * (leg ν d / leg ν l) =
      max 0 b * (K * leg ν d / leg ν 1) by field_simp]
    linarith only [hx d (hr.trans hd) (hs' l hl hr),(le_abs_self _).trans hh,h₃]
  have hb : 0 < b := by
    by_contra! hh
    rw [max_eq_left hh,zero_mul,zero_mul,zero_div] at hz
    exact ha.not_ge hz
  rw [max_eq_right hb.le,le_div_iff₀ h₀] at hz
  rw [div_le_iff₀ hK,mul_right_comm b]
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end

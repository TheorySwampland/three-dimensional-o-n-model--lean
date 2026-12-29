module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Decay.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The leading radial estimate controls all pairs up to the chosen
cutoff. Beyond it the vanishing projection at a single common scale
gives the improved power for every pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Decay

open Critical MeasureTheory StatisticalMechanics
open Scaling.Equator.Window.Prediction (gap)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress (ConformalLaw)

variable {μ : FieldLaw 2} {Δ α c r : ℝ} {X U : Row} {b t q : ℕ} {i j : Site}

def cost (μ : FieldLaw 2) (α c : ℝ) (U : Row) :=
  2 * (1 + Row.pair μ U U / c) * (16^2 * ((16:ℝ)^α)^2)

theorem cost_nonneg (μ : FieldLaw 2) (α : ℝ) (hc₀ : 0 < c) (U : Row) :
    0 ≤ cost μ α c U := by
  have := Row.pair_nonneg μ U
  unfold cost
  positivity

theorem radius {k : ℝ} (hk : 0 < k) (hr : 16 ≤ r * k) :
    (scaleAt k hk).val ≤ r :=
  (div_le_iff₀ hk).mpr hr

private theorem distance {k : ℝ} (hk : 0 < k) (hd : k ≤ 2 * (gap i j:ℝ)) :
    8 ≤ (scaleAt k hk).val * gap i j := by
  change 8 ≤ 16/k * (gap i j:ℝ)
  rw [div_mul_eq_mul_div,le_div_iff₀ hk]
  linarith only [hd]

variable (hp : Positive μ Δ) (hc : ConformalLaw μ Δ) (hΔ : Δ ≤ 1)
  (hx : X.localCell) (hs : X.square μ) (h : CellPowers μ Δ α c r X U)

include hp hc hΔ hx hs h

theorem near (hq : 16 ≤ q) (hr : 16 ≤ r * q) (hb : 0 < b) (hk : gap i j ≤ b) :
    ((b:ℝ)^Δ)^2 * |Row.pair μ (X.translate Δ (embed i)) (X.translate Δ (embed j))| ≤
      Row.pair μ X X * ((q:ℝ)^2 * (b:ℝ)^2 / (1+(gap i j:ℝ))^2) := by
  have hn := Row.pair_nonneg μ X
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b from hb)
  rcases lt_or_ge (gap i j) q with hkq | hkq
  · refine (mul_le_mul (power_sq hΔ hb') (Row.translate_abs hc hx.1 hs _ _)
      (abs_nonneg _) (sq_nonneg _)).trans ?_
    rw [mul_comm,← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc (Row.pair μ X X)]
    have hh : 1 + (gap i j:ℝ) ≤ q := by rw [add_comm]; exact_mod_cast hkq
    rw [mul_comm ((b:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) (sq_nonneg _)) hn
  let k := 1 + (gap i j:ℝ)
  have hk' : 0 < k := by unfold k; positivity
  have hq' : (16:ℝ) ≤ q := by exact_mod_cast hq
  have hg : (q:ℝ) ≤ gap i j := Nat.cast_le.mpr hkq
  have hr' : 0 ≤ r := nonneg_of_mul_nonneg_left (by linarith only [hr] : 0 ≤ r * q)
    (by linarith only [hq'] : 0 < (q:ℝ))
  have hd : (scaleAt k hk').val ≤ r :=
    radius hk' (hr.trans (mul_le_mul_of_nonneg_left
      (hg.trans (le_add_of_nonneg_left zero_le_one)) hr'))
  have ha := (hp.gap_abs hc hx hs (hd.trans h.radius) (distance (i := i) (j := j) hk'
    (by unfold k; linarith only [hg,hq']))).trans (h.leading hp hc hd)
  rw [Row.pair_anchor hc hx.1 hx.1] at ha
  refine (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans ?_
  rw [← mul_assoc,mul_comm _ (Row.pair μ X X),mul_assoc]
  refine mul_le_mul_of_nonneg_left ((leading hΔ (by linarith only [hb']) hk' ?_).trans ?_) hn
  · unfold k
    linarith only [hb',show (gap i j:ℝ) ≤ b from Nat.cast_le.mpr hk]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hq' 2) (sq_nonneg _))
    (sq_nonneg _)

theorem far (hu : U.compact) (ht : 0 < t) (hb : t ≤ b)
    (hr : (scaleAt (t:ℝ) (Nat.cast_pos.mpr ht)).val ≤ r)
    (hz : Sphere.coefficient μ Δ (scaleAt (t:ℝ) (Nat.cast_pos.mpr ht))
      (X.anchor Δ) (U.anchor Δ) = 0) (hk : t < gap i j) :
    ((b:ℝ)^Δ)^2 * |Row.pair μ (X.translate Δ (embed i)) (X.translate Δ (embed j))| ≤
      Row.pair μ X X * (farCost 1 1 (cost μ α c U) * saving α b t) := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hd := hp.gap_abs hc hx hs (hr.trans h.radius)
    (distance (i := i) (j := j) ht' (by linarith only [show (t:ℝ) < gap i j from Nat.cast_lt.mpr hk,ht']))
  have ha := h.bound hp hc hr
  rw [residual,projected,hz,form_sub hc h.left.good h.right.good h.first h.second,
    Row.pair_anchor hc hx.1 hx.1,Row.pair_anchor hc hu hu] at ha
  simp only [mul_zero,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at ha
  have hn := Row.pair_nonneg μ X
  have hu := Row.pair_nonneg μ U
  have hc₀ := h.positive
  refine (mul_le_mul_of_nonneg_left (hd.trans ha) (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (improved hΔ ht hb α)
    (show 0 ≤ 2 * (1 + Row.pair μ U U / c) * Row.pair μ X X by positivity)).trans ?_
  have hcost : cost μ α c U ≤ farCost 1 1 (cost μ α c U) := by
    unfold farCost
    linarith only [cost_nonneg μ α hc₀ U]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost
    (by unfold saving; positivity)) hn)
  unfold cost
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Decay
end

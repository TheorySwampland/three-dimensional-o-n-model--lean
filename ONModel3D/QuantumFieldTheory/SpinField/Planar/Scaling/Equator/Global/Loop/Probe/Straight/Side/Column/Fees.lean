module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Proximity
public import UniqueCFT.Entropy.Inner.Far.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At a good frame the price of a fixed pair of separated regions
eventually fits the common four-tip budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Column

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open Window.Pulse

open UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

variable {S : Finset Sweep.Site → ℝ} {M C d : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {P Q : Set ℂ}

open UniqueCFT.Entropy.Sweep.Inner.Far
open UniqueCFT.Entropy.Sweep.Inner.Far.Column

variable {g : UniqueCFT.Entropy.Sweep.Inner.Far.Column} {r e : ℝ}

open UniqueCFT.Entropy.Sweep.Column (Proximity)

def Fees (g : UniqueCFT.Entropy.Sweep.Inner.Far.Column) (r : ℝ) (U : ℕ → Finset Sweep.Site)
    (R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ) (ω : Circle × ℂ) (e : ℝ) : Prop :=
  ∀ {P Q : Set ℂ}, Proximity P Q (g.tips r) (20*g.L) (g.ρ/10^7) (10^8) →
    ∀ᶠ k in atTop, Budget (U k) (R k)
      (clip (U k) (position ω) P) (clip (U k) (position ω) Q) e

private def padding : ℝ := 2 + 20*10000*10^7

private theorem padding_large : 1 ≤ padding := by norm_num [padding]

private theorem ratio (h : g.Valid) : 2 + 20*g.L/(g.ρ/10^7) ≤ padding / g.b^2 := by
  have hb := h.edge.1
  have hp := h.length_pos
  have hc := rpow_pos_of_pos hb (1/12:ℝ)
  have he : 20*g.L/(g.ρ/10^7) = (20*10000*10^7)/(g.b*g.b^(1/12:ℝ)) := by
    rw [ρ,tilt]
    field_simp
    ring
  rw [he,padding,add_div]
  refine add_le_add ((le_div_iff₀ (by positivity)).mpr ?_)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  · linarith only [pow_le_pow_left₀ hb.le h.b_small 2]
  · rw [sq]
    exact mul_le_mul_of_nonneg_left (self_le_rpow_of_le_one hb.le h.b_small (by norm_num)) hb.le

private theorem growth (h : g.Valid) :
    1 + log (2+20*g.L/(g.ρ/10^7)) ≤ (17+log padding) * g.b^(-(1/8):ℝ) := by
  have hb := h.edge.1
  have hl := h.length_pos
  have hd := h.depth_pos
  have hp := zero_lt_one.trans_le padding_large
  have hh := log_le_log (by positivity) (ratio h)
  rw [log_div hp.ne' (by positivity),log_pow,Nat.cast_ofNat] at hh
  have hu := one_le_rpow_of_pos_of_le_one_of_nonpos hb h.b_small
    (by norm_num : -(1/8:ℝ) ≤ 0)
  have hw := le_mul_of_one_le_right (log_nonneg padding_large) hu
  have he := add_one_le_exp (log g.b * (-(1/8):ℝ))
  rw [← rpow_def_of_pos hb] at he
  linarith only [hu,hw,he,hh]

theorem exists_fees (h : Tube.Box S U R) (hs : StripEntropy S M) (hc : 0 ≤ C) (d : ℝ) :
    ∃ E : ℝ, 0 < E ∧ ∀ ω, Tube.Box.Bound U R ω C d →
      ∀ g : UniqueCFT.Entropy.Sweep.Inner.Far.Column, g.Valid → ∀ r,
        Fees g r U R ω (E * g.b ^ (-(1/8) : ℝ)) := by
  obtain ⟨F,hF,hb⟩ := Crown.exists_proximity h hs.site hc (d := d)
    (by norm_num : (1:ℝ) ≤ 10^8)
  have hh := log_nonneg padding_large
  refine ⟨F*4*(17+log padding),by positivity,?_⟩
  intro ω hw g hg r P Q hp
  have hd : 0 < g.ρ/10^7 := div_pos hg.depth_pos (by norm_num)
  have hu : g.ρ/10^7 ≤ 20*g.L := by
    linarith only [hg.depth_le,hg.scale,hg.order_end,hg.far_end]
  filter_upwards [hb ω hw hd hu hp] with k hk
  refine ⟨hk.disjoint,fun Z hZ => (hk.bound Z hZ).trans ?_⟩
  have ht : ((g.tips r).card : ℝ) ≤ 4 := by exact_mod_cast g.tips_card r
  rw [mul_assoc (F*4)]
  have h₁ := mul_le_mul_of_nonneg_left (growth hg)
    (mul_nonneg hF.le (Nat.cast_nonneg (g.tips r).card))
  exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hF.le)
    (mul_nonneg (by positivity) (rpow_nonneg hg.edge.1.le _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Column
end

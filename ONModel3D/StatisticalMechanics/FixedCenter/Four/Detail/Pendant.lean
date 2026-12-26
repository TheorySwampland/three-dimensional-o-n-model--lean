module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail.Adapt
import Mathlib.Tactic

/-! The conditional mean at a pendant which has not yet been read is,
up to a small uniform error, the lattice prediction times the zero-field
response. A low pendant prediction therefore requires a lattice deviation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail

open Filter MeasureTheory LeeYang PhaseDiagram Moderate
open Record (lattice readings reading outcomeLaw Outcome)
open Five.Harmonic (second continuous_second)
open scoped Topology

variable {N : ℕ+} {a b : Fin N} {β s h u α : ℝ} {k : ℕ}
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

local notation "T" => DyadicTorus k
local notation "Λ" => Vertex (DyadicTorus k)

variable {p B : ℝ}
  {R : (DyadicTorus k → Bool) → (Vertex (DyadicTorus k) → Spin N) →
    Finset (Vertex (DyadicTorus k))}

open Moderate.Pressure (planeRatio)
open LayerBridge.Capacity (mean_const_mul)

theorem pointwise (hab : a ≠ b) (w : Pressure.Window β a b k u s h)
    (ht : u ^ (4.01:ℝ) ≤ u ^ 4 / 64) (he : 4 * Real.exp 4 * (h+s) ≤ u ^ 4 / 64)
    {i : T} {S : Finset Λ} (hi : .inr i ∉ S) (τ : Λ → Spin N) :
    let H := dyadicAction β a b k s h
    let g := look hab H (fun σ => second a b (σ (.inl i))) S τ
    let m := mean H (fun σ => second a b (σ (.inl 0)))
    u^8 * (if look hab H (fun σ => second a b (σ (.inr i))) S τ < u^(4.01:ℝ)
      then (1:ℝ) else 0) ≤ 1024 * planeRatio N ^ 2 * (g - m)^2 := by
  intro H g m
  split_ifs with hi'
  · have hh := Compare.mean_attach_reading (β := β) hab w.plane w.sle w.hpos.le w.upper
      (dyadicProjection k) 0 (continuous_second a b) (Group.abs_second_le a b)
    have hg := Compare.look_attach_reading (β := β) hab w.plane w.sle w.hpos.le w.upper
      (dyadicProjection k) hi (continuous_second a b) (Group.abs_second_le a b) τ
    simp only [Group.leaf_second, mean_const_mul] at hh
    simp only [Group.leaf_second, Record.look_const_mul] at hg
    change |Pressure.second β a b k s h - planeRatio N * m| ≤ _ at hh
    change |look hab H (fun σ => second a b (σ (.inr i))) S τ - planeRatio N * g| ≤ _ at hg
    have h1 : u^4 ≤ 32 * (planeRatio N * (m - g)) := by
      linarith only [ht, he, hi', w.lower, (abs_le.mp hh).2, (abs_le.mp hg).1]
    have h2 := pow_le_pow_left₀ (show 0 ≤ u ^ 4 by positivity) h1 2
    exact le_trans (le_of_eq (by ring : u^8 * (1:ℝ) = (u^4)^2)) (h2.trans_eq (by ring))
  · rw [mul_zero]
    positivity

theorem expected (hab : a ≠ b) (w : Pressure.Window β a b k u s h)
    (ht : u ^ (4.01:ℝ) ≤ u ^ 4 / 64) (he : 4 * Real.exp 4 * (h+s) ≤ u ^ 4 / 64)
    {i : T} (hR : Reads a b R) (hi : ∀ ω τ, .inr i ∉ R ω τ) (ω : T → Bool) :
    let H := dyadicAction β a b k s h
    let m := mean H (fun σ => second a b (σ (.inl 0)))
    u^8 * mean H (fun τ => if look hab H (fun σ => second a b (σ (.inr i))) (R ω τ) τ <
      u^(4.01:ℝ) then 1 else 0) ≤ 1024 * planeRatio N ^ 2 * mean H (fun τ =>
        (look hab H (fun σ => second a b (σ (.inl i))) (R ω τ) τ - m)^2) := by
  intro H m
  let F (σ : Λ → Spin N) := second a b (σ (.inl i))
  let g (τ : Λ → Spin N) := look hab H F (R ω τ) τ
  have hc : Continuous H := Record.continuous_dyadicAction _ _ _ _ _ _
  have hf : Continuous F := (continuous_second _ _).comp (continuous_apply _)
  have := Record.law_probability hc
  have hm : Measurable g := Record.measurable_adapted_look hab hc hf (hR ω).2.1
  have hg (τ) : |g τ| ≤ 1 :=
    Record.abs_look_le hab hc hf (fun _ => Group.abs_second_le a b _) τ
  have hv : Integrable (fun τ => (g τ - m)^2) (Record.law H) := by
    refine Integrable.of_bound ((hm.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((1 + |m|)^2) (.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hg τ) le_rfl)) _
  rw [Record.mean_eq_integral, Record.mean_eq_integral, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun τ => ?_) (hv.const_mul _) (.of_forall fun τ =>
    pointwise hab w ht he (hi ω τ) τ)
  simp only [Pi.zero_apply]
  split_ifs <;> positivity

theorem tail_of_gain (hab : a ≠ b) (w : Pressure.Window β a b k u s h)
    (ht : u ^ (4.01:ℝ) ≤ u ^ 4 / 64) (he : 4 * Real.exp 4 * (h+s) ≤ u ^ 4 / 64)
    {i : T} (hR : Reads a b R) (hi : ∀ ω τ, .inr i ∉ R ω τ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hgain : gain (lattice β a b k s h) (outcomeLaw a b p) (reading hab s h) (second a b) ≤
      V * B) :
    let H := dyadicAction β a b k s h
    u^8 * ∑ ω, coin p ω * mean H (fun τ =>
      if look hab H (fun σ => second a b (σ (.inr i))) (R ω τ) τ < u^(4.01:ℝ) then 1 else 0) ≤
        1024 * planeRatio N ^ 2 * B := by
  intro H
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (subrecord hab w hp hp' hR (continuous_second a b) hgain i) (by positivity))
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [mul_left_comm (u ^ 8), mul_left_comm (1024 * planeRatio N ^ 2)]
  exact mul_le_mul_of_nonneg_left (expected hab w ht he hR hi ω) (Record.coin_nonneg hp hp' ω)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail
end

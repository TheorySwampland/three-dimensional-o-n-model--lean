module

public import ONModel3D.StatisticalMechanics.Cylinder.Origin.Geometric
public import ONModel3D.StatisticalMechanics.Cylinder.Origin.Variation
public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Definition
import Mathlib.Tactic

/-! Compare widths at the same physical field. Both endpoints of
that comparison lie inside the respective variation intervals. Then
double the width geometrically starting at any even width. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Origin

open Filter
open Shape (widths width_pos magnetic)
open Excess (lower upper)
open scoped Topology

variable {N : ℕ+} {β ρ m δ C : ℝ} {r : ℕ} [NeZero r]

private theorem jump (hδ : 0 < δ) (hC : 0 < C) (hc : Mass.Close N β ρ m r δ)
    (hw : ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      |magnetic N L β ρ m r t - magnetic N L β ρ m r (lower δ L)| ≤
        C * (L.val:ℝ)^(-(1/200):ℝ)) :
    ∀ᶠ L in widths,
      |magnetic N (2*L) β ρ m r (lower δ (2*L)) - magnetic N L β ρ m r (lower δ L)| ≤
        (2*C+1) * (L.val:ℝ)^(-(1/200):ℝ) := by
  filter_upwards [hc,hw,Excess.double_width.eventually hw,
    (Excess.upper_far hδ).eventually_ge_atTop 4,
    (Excess.lower_small hδ).eventually_le_const zero_lt_one] with L hL h₁ h₂ hu hl
  let t := upper δ L / 4
  have ht : t ∈ Set.Icc (lower δ L) (2 * upper δ L) := by
    unfold t
    exact ⟨by linarith only [hu,hl],by linarith only [hu]⟩
  have ht' : 4*t ∈ Set.Icc (lower δ (2*L)) (2 * upper δ (2*L)) := by
    unfold t
    constructor
    · linarith only [Excess.lower_double hδ L,hl,hu]
    linarith only [Excess.upper_double hδ L,hu]
  have h₃ := (hL t ⟨le_rfl,by unfold t; linarith only [hu]⟩).1
  have h₄ := h₁ t ht
  have h₅ := h₂ (4*t) ht'
  have hp : ((2*L:ℕ+).val:ℝ)^(-(1/200):ℝ) ≤ (L.val:ℝ)^(-(1/200):ℝ) :=
    Real.rpow_le_rpow_of_nonpos (width_pos L) (by rw [Excess.twice_val]; linarith [width_pos L])
      (by norm_num)
  have h₆ : 1 / (L.val:ℝ) ≤ (L.val:ℝ)^(-(1/200):ℝ) := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast L.pos) (by norm_num)
  rw [abs_sub_comm] at h₅ h₃
  refine (abs_sub_le _ (magnetic N (2*L) β ρ m r (4*t)) _).trans ?_
  refine (add_le_add (h₅.trans (mul_le_mul_of_nonneg_left hp hC.le))
    ((abs_sub_le _ (magnetic N L β ρ m r t) _).trans
      (add_le_add (h₃.trans h₆) h₄))).trans_eq ?_
  ring

/-- Uniform rate to the spontaneous magnetization in the full field window. -/
theorem bound (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hd : δ < 1/1000)
    (hr : Connected.Riccati N β ρ (spontaneousMagnetization N β) r δ)
    (hc : Mass.Close N β ρ (spontaneousMagnetization N β) r δ) :
    ∃ C > (0:ℝ), ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      |magnetic N L β ρ (spontaneousMagnetization N β) r t - spontaneousMagnetization N β| ≤
        C * (L.val:ℝ)^(-(1/200):ℝ) := by
  obtain ⟨C,hC,hw⟩ := movement hN hβ hm hρ hδ hd hr
  have hl := low_limit hN hβ hm hρ r hδ (by linarith only [hd])
  obtain ⟨K,hK,h⟩ := geometric (by norm_num : (0:ℝ) < 1/200) hl
    (by positivity : 0 < 2*C+1) (jump hδ hC hc hw)
  refine ⟨C+K,by positivity,?_⟩
  filter_upwards [hw,h] with L hL hL' t ht
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (hL t ht) hL')

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Origin

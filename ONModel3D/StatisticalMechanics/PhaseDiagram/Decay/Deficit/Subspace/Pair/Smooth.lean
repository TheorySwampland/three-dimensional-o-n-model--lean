module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Pair.Tail

/-! Short- and long-distance parts of a cell average of the two-point kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {η C : ℝ} {R d : ℕ} {S V : Finset Site} {L : Site → Site → ℝ}

def shortRange (L : Site → Site → ℝ) (d : ℕ) (x y : Site) : ℝ :=
  if radius (y-x) < d then L x y else 0

def longRange (L : Site → Site → ℝ) (d : ℕ) (x y : Site) : ℝ :=
  if d ≤ radius (y-x) then L x y else 0

theorem range_split (L : Site → Site → ℝ) (d : ℕ) (x y : Site) :
    L x y = shortRange L d x y + longRange L d x y := by
  by_cases hx : radius (y-x) < d
  · simp [shortRange, longRange, hx, not_le.mpr hx]
  · simp [shortRange, longRange, hx, le_of_not_gt hx]

namespace Pairing

theorem short_nonneg (h : Pairing S R η C L) (x y : Site) (d : ℕ) :
    0 ≤ shortRange L d x y := by
  unfold shortRange
  split
  · exact h.nonneg _ _
  · rfl

theorem short_sum (h : Pairing S R η C L) (hd : 1 ≤ d) (hd' : d ≤ R)
    {x : Site} (hx : x ∈ S) :
    ∑ y ∈ S, shortRange L d x y ≤ C * gain R η d := by
  rw [show (∑ y ∈ S, shortRange L d x y) = (∑ y ∈ S with radius (y-x) < d, L x y) from
    (sum_filter _ _).symm]
  exact h.near x hx _ hd hd'

theorem smooth_short (h : Pairing S R η C L) (hd : 1 ≤ d) (hd' : d ≤ R)
    (hV : V ⊆ S) (hv : #V ≤ d^3) :
    ∑ y ∈ S, (∑ x ∈ V, shortRange L d x y)^2 ≤ (d:ℝ)^3 * (C * gain R η d)^2 := by
  have hn (x y) := h.short_nonneg x y d
  have hu (y) (hy : y ∈ S) : ∑ x ∈ V, shortRange L d x y ≤ C * gain R η d := by
    refine (sum_le_sum_of_subset_of_nonneg hV (f := fun x => shortRange L d x y)
      (fun _ _ _ => hn _ _)).trans ?_
    refine le_trans ?_ (h.short_sum hd hd' hy)
    exact sum_le_sum fun x _ => le_of_eq (by rw [shortRange, shortRange, h.symm x y,
      Growth.radius_comm x y])
  have hh : ∑ y ∈ S, ∑ x ∈ V, shortRange L d x y ≤ (d:ℝ)^3 * (C*gain R η d) := by
    rw [sum_comm]
    refine (sum_le_sum fun x hx => h.short_sum hd hd' (hV hx)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (mul_nonneg h.constant.le gain_nonneg)
  refine (sum_le_sum fun y hy => (sq _).le.trans (mul_le_mul_of_nonneg_right (hu y hy)
    (sum_nonneg fun _ _ => hn _ _))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg h.constant.le gain_nonneg)).trans_eq (by ring)

theorem smooth_long (h : Pairing S R η C L) (hd : 1 ≤ d)
    (hV : V ⊆ S) (hv : #V ≤ d^3) :
    ∑ y ∈ S, (∑ x ∈ V, longRange L d x y)^2 ≤
      (d:ℝ)^3 * ((d:ℝ)^3 * (250 * expense R η C d)) := by
  have hc : (#V:ℝ) ≤ (d:ℝ)^3 := by exact_mod_cast hv
  have hh (x) (hx : x ∈ V) : ∑ y ∈ S, longRange L d x y ^ 2 ≤ 250 * expense R η C d := by
    simpa only [longRange, sum_filter, ite_pow, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] using h.tail (hV hx) hd
  refine (sum_le_sum fun y _ => sq_sum_le_card_mul_sum_sq (s := V)
    (f := fun x => longRange L d x y)).trans ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul hc ((sum_le_sum hh).trans ?_) (by positivity) (by positivity)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) expense_nonneg)

end Pairing

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end

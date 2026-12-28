module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large real times move the singularities off compact pairs
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology


open Complex Set

variable {x y : Point 2}

theorem denominator_lower (hx : x ∈ region) (hy : y ∈ region) (z : ℂ) :
    |rise x y * Real.exp z.re + fall x y * Real.exp (-z.re) - profile x y| ≤
      ‖denominatorAt z x y‖ := by
  have hk := factor_pos (-z.re) hy
  have h := vertical_lower hx (moves (-z.re) hy) z.im
  rw [interval_eq, rise_move _ _ hy, fall_move _ _ hy, profile_move _ _ hy, neg_neg,
    ← mul_add, ← mul_sub, abs_mul, abs_of_pos hk, recenter z x hy, norm_mul, norm_real,
    Real.norm_eq_abs, abs_of_pos hk] at h
  exact (mul_le_mul_iff_of_pos_left hk).mp h

variable {K : Set (Point 2 × Point 2)}

private theorem threshold (hk : IsCompact K)
    {u : Point 2 × Point 2 → ℝ} (hc : Continuous u) (hp : ∀ p ∈ K, 0 < u p) :
    ∃ R : ℝ, ∀ p ∈ K, ∀ t : ℝ, R ≤ t → 1 + profile p.1 p.2 ≤ u p * Real.exp t := by
  have ha : Continuous (fun p : Point 2 × Point 2 => 1 + profile p.1 p.2) := by
    unfold profile center minkowski
    fun_prop
  obtain ⟨R, hr⟩ := hk.exists_bound_of_continuousOn
    (ha.continuousOn.div hc.continuousOn (fun p h => (hp p h).ne'))
  refine ⟨R, fun p h t ht => ?_⟩
  have he := hr p h
  rw [Real.norm_eq_abs] at he
  apply (div_le_iff₀' (hp p h)).mp
  exact (le_abs_self _).trans (he.trans (ht.trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp t))))

theorem denominator_far (hk : IsCompact K)
    (hs : ∀ p ∈ K, p.1 ∈ region ∧ p.2 ∈ region) :
    ∃ R : ℝ, ∀ p ∈ K, ∀ z : ℂ, R ≤ |z.re| → 1 ≤ ‖denominatorAt z p.1 p.2‖ := by
  have hr : Continuous (fun p : Point 2 × Point 2 => rise p.1 p.2) := by
    unfold rise plus minus minkowski
    fun_prop
  have hf : Continuous (fun p : Point 2 × Point 2 => fall p.1 p.2) := by
    unfold fall plus minus minkowski
    fun_prop
  obtain ⟨a, ha⟩ := threshold hk hr (fun p h => rise_pos (hs p h).1 (hs p h).2)
  obtain ⟨b, hb⟩ := threshold hk hf (fun p h => fall_pos (hs p h).1 (hs p h).2)
  refine ⟨max a b, fun p hp z hz => ?_⟩
  obtain ⟨hx, hy⟩ := hs p hp
  refine le_trans (le_trans ?_ (le_abs_self _)) (denominator_lower hx hy z)
  rw [le_sub_iff_add_le]
  rcases le_total 0 z.re with h | h
  · rw [abs_of_nonneg h] at hz
    exact (ha p hp _ (le_of_max_le_left hz)).trans
      (le_add_of_nonneg_right (mul_pos (fall_pos hx hy) (Real.exp_pos _)).le)
  · rw [abs_of_nonpos h] at hz
    exact (hb p hp _ (le_of_max_le_right hz)).trans
      (le_add_of_nonneg_left (mul_pos (rise_pos hx hy) (Real.exp_pos _)).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end

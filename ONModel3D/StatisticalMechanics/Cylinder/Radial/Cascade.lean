module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Source
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Travel
import Mathlib.Tactic

/-! At side k, averaging displacements costs at most three times the square root of k. Sum until half the width and then average over all translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Cylinder.Periodic (T)
open FixedCenter.Large (prismMap)

namespace Weight

def share (r l k : ℝ) := (6*r+9) * √l - 9 * √k + 1

theorem share_step (r l k : ℝ) :
    3 * k / √k + share r l (2*k) ≤ share r l k := by
  have h : 4 ≤ 3 * Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [share, share, mul_div_assoc, Real.div_sqrt, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg k)]

theorem share_last {r l k : ℝ} (hr : 0 ≤ r) (hl : k ≤ l) (hd : l ≤ 2*k) :
    3 * (r*l) / √k + 1 ≤ share r l k := by
  have h : l / √k ≤ 2 * √l := by
    refine (div_le_div_of_nonneg_right hd (Real.sqrt_nonneg k)).trans ?_
    rw [mul_div_assoc, Real.div_sqrt]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) zero_le_two
  rw [share]
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 3*r by positivity)
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h', Real.sqrt_le_sqrt hl]

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {h C J : ℝ}
  {L : ℕ+} {r k : ℕ} [NeZero r] {b : Ω → T (r*L.val) L → ℝ}

variable (F : Frame μ (prismMap (r*L.val) L.val) h C J)
  (hb : Source μ (prismMap (r*L.val) L.val) L.val b C)

include hb in
theorem cascade (hk : 0 < k) (hl : k ≤ L.val) :
    |F.pair (smooth (prismMap (r*L.val) L.val) k b) 0| ≤
      share r L.val k * rate (T (r*L.val) L) C J := by
  let p := prismMap (r*L.val) L.val
  let R := rate (T (r*L.val) L) C J
  have hr : 0 ≤ R := rate_nonneg _ F.pos.le _
  induction eq : L.val - k using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    have hc := continuous_smooth p k hb.continuous
    have hs : Step (F.pair (smooth p k b)) (R / √k) :=
      F.pair_step hk' hc (hb.local_four hk hl)
    by_cases h2 : 2*k ≤ L.val
    · have hi := ih (L.val - 2*k) (by omega) (k := 2*k) (by omega) h2 rfl
      have hd := F.average hc (Typical.cube_nonempty (by decide : 0 < 2))
        (fun i => p (k • i)) (smooth_double p k b)
        (hs.corner (by positivity) k)
      refine (hd.trans (add_le_add le_rfl hi)).trans ?_
      rw [Nat.cast_mul, Nat.cast_ofNat]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (share_step r L.val k) hr)
      unfold R
      ring

    · have hd := F.average hc univ_nonempty id (flat_eq _)
        (fun i _ => hs.all (by positivity) (Nat.le_mul_of_pos_left _ (NeZero.pos r)) i)
      rw [flat_smooth _ _ k hk] at hd
      refine (hd.trans (add_le_add le_rfl (F.flat_le hb))).trans ?_
      rw [Nat.cast_mul]
      have hq := share_last (Nat.cast_nonneg (α := ℝ) r) (by exact_mod_cast hl :
        (k:ℝ) ≤ L.val) (by exact_mod_cast (lt_of_not_ge h2).le)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hq hr)
      unfold R
      ring

include hb in
theorem full :
    |F.pair b 0| ≤ share r L.val 1 * rate (T (r*L.val) L) C J := by
  simpa only [smooth_one, Nat.cast_one] using cascade F hb (by decide : 0 < 1) L.pos

end Weight


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end

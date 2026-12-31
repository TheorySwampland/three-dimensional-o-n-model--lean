module

public import ONModel3D.StatisticalMechanics.Cylinder.Block.Decay
public import ONModel3D.StatisticalMechanics.Cylinder.Block.Reserve
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Travel
import Mathlib.Tactic

/-! Apply the representative comparison to successive translation averages.
The fourth moment decay pays for the full translation at each scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block

open MeasureTheory Finset Radial.Weight
open Cylinder.Periodic (T)
open FixedCenter.Large (prismMap)

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {h B C J : ℝ}
  {L : ℕ+} {r k n : ℕ} [NeZero r] {b m f : Ω → T (r*L.val) L → ℝ}

theorem cascade (F : Frame μ (prismMap (r*L.val) L.val) h C J)
    (hb : Decay μ (prismMap (r*L.val) L.val) L.val b C) (hk : 0 < k) (hl : k ≤ L.val) :
    |F.pair (smooth (prismMap (r*L.val) L.val) k b) 0| ≤
      reserve r L.val k * rate (T (r*L.val) L) C J := by
  let p := prismMap (r*L.val) L.val
  let R := rate (T (r*L.val) L) C J
  have hr : 0 ≤ R := rate_nonneg _ F.pos.le _
  induction eq : L.val - k using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    have hc := continuous_smooth p k hb.continuous
    have hs : Step (F.pair (smooth p k b)) (R / k) := by
      intro x j
      simpa only [Real.sqrt_sq hk'.le] using
        F.pair_step (sq_pos_of_pos hk') hc (hb.smoothed hk hl) x j
    by_cases h2 : 2*k ≤ L.val
    · have hi := ih (L.val - 2*k) (by omega) (k := 2*k) (by omega) h2 rfl
      have hd := F.average hc (Typical.cube_nonempty (by decide : 0 < 2))
        (fun i => p (k • i)) (smooth_double p k b) (hs.corner (by positivity) k)
      refine (hd.trans (add_le_add le_rfl hi)).trans ?_
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have hq := reserve_step (by exact_mod_cast hk : 1 ≤ (k:ℝ)) r L.val
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hq hr)
      unfold R
      field_simp
    · have hd := F.average hc univ_nonempty id (flat_eq _)
        (fun i _ => hs.all (by positivity) (Nat.le_mul_of_pos_left _ (NeZero.pos r)) i)
      rw [flat_smooth _ _ k hk] at hd
      have hf := F.flat_le (hb.coarse F.pos.le)
      refine (hd.trans (add_le_add le_rfl hf)).trans ?_
      rw [Nat.cast_mul]
      have hq := reserve_last (Nat.cast_nonneg (α := ℝ) r) hk' (by exact_mod_cast hl :
        (k:ℝ) ≤ L.val) (by exact_mod_cast (lt_of_not_ge h2).le)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hq hr)
      unfold R
      ring

theorem Fourth.pair_le (hB : Fourth μ (prismMap (r*L.val) L.val) L.val n m f B)
    (F : Frame μ (prismMap (r*L.val) L.val) h C J) (hn : 0 < n)
    (hc : Continuous fun σ i => m σ i * f σ i) (hBC : B ≤ C) :
    |F.pair (fun σ i => m σ i * f σ i) 0| ≤
      √n * (reserve r L.val 1 * rate (T (r*L.val) L) C J) := by
  have hi := cascade F (hB.decay hn hc F.pos.le hBC) (by decide : 0 < 1) L.pos
  simp only [smooth_one, Nat.cast_one, Frame.pair, mul_assoc (√n)⁻¹, ← mul_sum,
    integral_const_mul, abs_mul, abs_of_pos (by positivity : 0 < (√n)⁻¹)] at hi
  exact (inv_mul_le_iff₀ (by positivity : 0 < √n)).mp hi

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block
end

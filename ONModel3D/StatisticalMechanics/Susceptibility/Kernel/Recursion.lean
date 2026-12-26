module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Contract

/-! Two consequences of shell contraction. The first gives a tail recursion,
the second absorbs the third moment outside the chosen shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open PhaseDiagram.Decay.Radial (rad rad_add_le rad_neg)

variable {β : ℝ} {T : Site → ℝ}

theorem rad_shift (z x : Site) : rad x ≤ rad z + rad (z - x) := by
  have h := rad_add_le z (-(z - x))
  rw [rad_neg, ← sub_eq_add_neg, sub_sub_cancel] at h
  exact h

namespace CutBound

variable (B : CutBound β T)

include B

theorem step (q r : ℕ) :
    (q : ℝ) ^ 3 * (∑' x, if r + 2 * q ≤ rad x then T x else 0) ≤
      12 * β * (∑' x, (rad x : ℝ) ^ 2 * T x) *
        ∑' x, if r ≤ rad x then T x else 0 := by
  let w (t : ℕ) (x : Site) : ℝ := if t ≤ rad x then 1 else 0
  have hw (t x) : 0 ≤ w t x := ite_nonneg zero_le_one le_rfl
  have hs : Summable fun x => w r x * T x := by
    refine Summable.of_nonneg_of_le (fun x => mul_nonneg (hw _ _) (B.nonneg x))
      (fun x => mul_le_of_le_one_left (B.nonneg x) ?_) B.summable
    unfold w
    split_ifs <;> simp
  have h0 (x) (hx : rad x < 2*q) : w (r+2*q) x = 0 := ite_eq_right (by omega)
  have hd (z) (hz : rad z ≤ 2*q) (x) : w (r+2*q) x ≤ w r (z-x) := by
    by_cases hx : r + 2*q ≤ rad x
    · have hl := rad_shift z x
      have he : r ≤ rad (z-x) := by omega
      simp only [w, ite_eq_left hx, ite_eq_left he, le_refl]
    rw [show w (r+2*q) x = 0 from ite_eq_right hx]
    exact hw _ _
  simpa only [w, ite_mul, one_mul, zero_mul] using B.contract q (hw _) (hw _) hs h0 hd

theorem outer (p q : ℕ) :
    (q : ℝ) ^ 3 * (∑' x, if 4 * q ≤ rad x then (rad x : ℝ) ^ p * T x else 0) ≤
      12 * β * (∑' x, (rad x : ℝ) ^ 2 * T x) *
        (2 ^ p * ∑' x, (rad x : ℝ) ^ p * T x) := by
  let w (x : Site) := if 4 * q ≤ rad x then (rad x : ℝ) ^ p else 0
  let W (x : Site) := 2 ^ p * (rad x : ℝ) ^ p
  have hs : Summable fun x => W x * T x := by
    simpa only [W, mul_assoc] using (B.moment p).mul_left (2 ^ p)
  have hw (x) : 0 ≤ w x := ite_nonneg (by positivity) le_rfl
  have hW (x) : 0 ≤ W x := by unfold W; positivity
  have h0 (x) (hx : rad x < 2*q) : w x = 0 := ite_eq_right (by omega)
  have hd (z) (hz : rad z ≤ 2*q) (x) : w x ≤ W (z-x) := by
    by_cases hx : 4 * q ≤ rad x
    · have hl := rad_shift z x
      have he : rad x ≤ 2 * rad (z-x) := by omega
      rw [show w x = _ from ite_eq_left hx]
      unfold W
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast he) _
    rw [show w x = 0 from ite_eq_right hx]
    exact hW _
  have h := B.contract q hw hW hs h0 hd
  have he : (∑' x, W x * T x) = 2 ^ p * ∑' x, (rad x : ℝ) ^ p * T x := by
    simp only [W, mul_assoc]
    rw [tsum_mul_left]
  rw [he] at h
  simpa only [w, ite_mul, zero_mul] using h

theorem inner (p : ℕ) {q : ℕ} (hq : 0 < q)
    (hc : 24 * β * (∑' x, (rad x : ℝ) ^ 2 * T x) * 2 ^ p ≤ (q : ℝ) ^ 3) :
    (∑' x, (rad x : ℝ) ^ p * T x) ≤
      2 * ∑' x, if rad x < 4 * q then (rad x : ℝ) ^ p * T x else 0 := by
  let M (x : Site) := (rad x : ℝ) ^ p * T x
  have hp (x) : 0 ≤ M x := mul_nonneg (by positivity) (B.nonneg x)
  have hs : Summable M := B.moment p
  have ht (P : Site → Prop) [DecidablePred P] : Summable fun x => if P x then M x else 0 :=
    Summable.of_nonneg_of_le (fun x => ite_nonneg (hp x) le_rfl)
      (fun x => by split_ifs; exact le_rfl; exact hp x) hs
  have he : (∑' x, M x) = (∑' x, if rad x < 4*q then M x else 0) +
      ∑' x, if 4*q ≤ rad x then M x else 0 := by
    rw [← (ht _).tsum_add (ht _)]
    refine tsum_congr fun x => ?_
    split_ifs <;> first | omega | simp
  have hm : 0 ≤ ∑' x, M x := tsum_nonneg hp
  have h1 := mul_le_mul_of_nonneg_right hc hm
  have h2 := B.outer p q
  refine le_of_mul_le_mul_left ?_ (show 0 < (q : ℝ) ^ 3 by positivity)
  change (q : ℝ) ^ 3 * (∑' x, M x) ≤ (q : ℝ) ^ 3 *
    (2 * ∑' x, if rad x < 4*q then M x else 0)
  unfold M at h1 he ⊢
  linarith only [h2, h1, congrArg ((q : ℝ) ^ 3 * ·) he]

end CutBound
end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end

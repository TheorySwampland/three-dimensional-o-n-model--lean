module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Shell

/-! Cut contraction with a weight. Summing over the cuts of radii between
q and 2q-1 gives the second moment divided by q cubed as contraction factor,
as in response/overlap.md (5) and response/scale.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open Finset PhaseDiagram
open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open Stiffness.Slab (fieldKernel)
open QuantumFieldTheory.SpinField.Critical.Cut (crossing crossing_ends)

variable {N : ℕ+} {β h : ℝ} {i j : Fin N} {T : Site → ℝ}

/-- A kernel with all moments and the same-field cut. -/
structure CutBound (β : ℝ) (T : Site → ℝ) : Prop where
  ferro : 0 ≤ β
  nonneg : ∀ x, 0 ≤ T x
  moment : ∀ p : ℕ, Summable fun x => (rad x : ℝ) ^ p * T x
  cut : ∀ {S : Finset Site} {a b : Site}, a ∈ S → b ∉ S →
    T (b - a) ≤ β * ∑ e ∈ crossing S, ends T a e * ends T b e

theorem bound (hN : 3 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    CutBound β (fieldKernel β i j h) := by
  have h2 : 2 ≤ N.val := by omega
  refine ⟨hβ.le, nonneg h2 hij hβ hh, fun p => ?_, cut hN hij hβ hh⟩
  refine (weighted_limit h2 hij hβ hh (w := fun x => (rad x : ℝ) ^ p) (C := 1) (d := p) ?_).1
  intro x
  rw [abs_of_nonneg (by positivity), one_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) _

namespace CutBound

variable (B : CutBound β T) {w W : Site → ℝ} {r q : ℕ}

include B

theorem summable : Summable T := by simpa only [pow_zero, one_mul] using B.moment 0

theorem sum_cut (hw : ∀ x, 0 ≤ w x) (hW : ∀ x, 0 ≤ W x)
    (hs : Summable fun x => W x * T x)
    (h0 : ∀ x, rad x ≤ r → w x = 0)
    (hd : ∀ z, rad z ≤ r + 1 → ∀ x, w x ≤ W (z - x)) :
    (∑' x, w x * T x) ≤ 2 * β * (∑' x, W x * T x) * ∑ e ∈ crossing (box r), ends T 0 e := by
  let C := ∑' x, W x * T x
  have hn (a : Site) (e : LatticeBond) : 0 ≤ ends T a e := add_nonneg (B.nonneg _) (B.nonneg _)
  refine Real.tsum_le_of_sum_le (fun x => mul_nonneg (hw x) (B.nonneg x)) fun A => ?_
  have ht (z : Site) (hz : rad z ≤ r + 1) : ∑ x ∈ A, w x * T (z - x) ≤ C := by
    refine (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hd z hz x) (B.nonneg _))).trans ?_
    let s := A.image (Equiv.subLeft z)
    refine le_trans (le_of_eq ?_) (hs.sum_le_tsum s fun x _ => mul_nonneg (hW x) (B.nonneg x))
    unfold s
    rw [sum_image (Equiv.subLeft z).injective.injOn]
    rfl
  have hu (x : Site) : w x * T x ≤
      ∑ e ∈ crossing (box r), β * ends T 0 e * (w x * ends T x e) := by
    have hx : w x * T x ≤ w x * (β * ∑ e ∈ crossing (box r), ends T 0 e * ends T x e) := by
      by_cases hx : x ∈ box r
      · rw [h0 x (mem_box_iff.mp hx), zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hw x)
      have hz : (0 : Site) ∈ box r := mem_box_iff.mpr (by simp)
      simpa only [sub_zero] using B.cut hz hx
    refine hx.trans_eq ?_
    rw [← mul_assoc, mul_sum]
    exact sum_congr rfl fun e _ => by ring
  refine (sum_le_sum fun x _ => hu x).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [← mul_sum]
  have hc : ∑ x ∈ A, w x * ends T x e ≤ C + C := by
    simp only [ends, mul_add, sum_add_distrib]
    obtain ⟨h1, h2⟩ := crossing_ends he
    exact add_le_add (ht _ (mem_box_iff.mp h1)) (ht _ (mem_box_iff.mp h2))
  refine (mul_le_mul_of_nonneg_left hc (mul_nonneg B.ferro (hn 0 e))).trans_eq ?_
  unfold C
  ring

theorem contract (q : ℕ) (hw : ∀ x, 0 ≤ w x) (hW : ∀ x, 0 ≤ W x)
    (hs : Summable fun x => W x * T x)
    (h0 : ∀ x, rad x < 2 * q → w x = 0)
    (hd : ∀ z, rad z ≤ 2 * q → ∀ x, w x ≤ W (z - x)) :
    (q : ℝ) ^ 3 * (∑' x, w x * T x) ≤
      12 * β * (∑' x, (rad x : ℝ) ^ 2 * T x) * ∑' x, W x * T x := by
  have h1 := sum_le_sum (s := Ico q (2*q)) fun r hr =>
    B.sum_cut (r := r) hw hW hs (fun x hx => h0 x (hx.trans_lt (mem_Ico.mp hr).2))
      (fun z hz => hd z (hz.trans (mem_Ico.mp hr).2))
  rw [sum_const, Nat.card_Ico, show 2*q - q = q by omega, nsmul_eq_mul, ← mul_sum] at h1
  have h2 := shell_second B.nonneg (B.moment 2) q (2*q)
  have hc : 0 ≤ 2 * β * ∑' x, W x * T x := mul_nonneg (mul_nonneg zero_le_two B.ferro)
    (tsum_nonneg fun x => mul_nonneg (hW x) (B.nonneg x))
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (q : ℝ))
  linarith only [h3, h4]

end CutBound
end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Separate.Mass

/-! The two marks are on independent double graphs. The extra pair
on the outer graph goes between opposite sheets and has no short-edge
factor. Only the inner pair requires a weighted row sum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control

open NonGaussian.Bridge
open Collision.Group (total total_add total_single)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {v w : I → ℝ} {hv : 0 ≤ v} {hw : 0 ≤ w}
    {R : Units I} {L u : ℝ} {d : ℕ} {p n s t : I → ℕ} {i j : I}

private theorem external (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    (hi : w i ≠ 0) (hj : w j ≠ 0) :
    counted g v (p + Pi.single i 1) n (s + Pi.single j 1) t ≤
      mass g v * ((d+2).factorial : ℝ) * (R.value p n s t * R.a i * R.b j) := by
  have hc (x y : Bool × I) (hx : sheets (p + Pi.single i 1) t x ≠ 0)
      (hy : sheets n (s + Pi.single j 1) y ≠ 0) :
      response (double g v hv) 1 x y ≤ R.a x.2 * R.b y.2 := by
    have hx' : (sheets p t + Pi.single (true,i) 1 : Bool × I → ℕ) x ≠ 0 := by
      rw [← sheets_single_left]
      rcases x with ⟨(_|_),k⟩ <;> simpa [sheets] using hx
    have hy' : (sheets n s + Pi.single (false,j) 1 : Bool × I → ℕ) y ≠ 0 := by
      rw [← sheets_single_right]
      rcases y with ⟨(_|_),k⟩ <;> simpa [sheets] using hy
    rcases support_single hx' with hp | rfl <;> rcases support_single hy' with hn | rfl
    · exact h.at_rest hf hp hn
    · exact (h.rest x (false,j)).trans_eq (by
        rw [hf.source _ _ (support_sheets hp) (.inr hj), mul_one])
    · exact (h.rest (true,i) y).trans_eq (by
        rw [hf.target _ _ (.inr hi) (support_sheets hn), mul_one])
    · exact h.cross i j hi hj
  have ht := Weight.counted_le g v hv (fun x => R.a x.2) (fun y => R.b y.2)
    (fun x => R.ha x.2) (fun y => R.hb y.2) _ _ _ _ hc
  have hd : total (p + Pi.single i 1) + total t ≤ d + 2 := by
    rw [total_add, total_single]
    have := hf.pos
    omega
  have hm : mass g v * ((total (p + Pi.single i 1) + total t).factorial : ℝ) ≤
      mass g v * ((d+2).factorial : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.factorial_le hd)) (mass_pos g _).le
  refine ht.trans ((mul_le_mul_of_nonneg_right hm
    (R.value_nonneg (p + Pi.single i 1) n (s + Pi.single j 1) t)).trans_eq ?_)
  rw [R.value_add_s, R.value_add_p]

theorem separated (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t) :
    Truncate.separated g v w p n s t ≤ budget g v w d * R.value p n s t * u ^ 2 := by
  have hb : 0 ≤ budget g v w d := mul_nonneg (mass_pos g _).le (Nat.cast_nonneg _)
  have hr : (∑ i, ∑ j, R.rate w i * R.rate w j * R.H j i) ≤ u ^ 2 := by
    have hs := h.inner.swap.sum_le hw
    simp only [Units.rate_swap] at hs
    exact hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (mul_nonneg hb (R.value_nonneg p n s t)))
  simp only [Truncate.separated, Truncate.pairs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hi : w i = 0
  · simp [Units.rate, hi]
  by_cases hj : w j = 0
  · simp [Units.rate, hj]
  have hp : counted g w (Pi.single j 1) 0 (Pi.single i 1) 0 ≤
      mass g w * (R.a j * R.b i * R.H j i) := by
    rw [counted_pair g w hw]
    exact mul_le_mul_of_nonneg_left (h.single (true,j) (false,i)) (mass_pos g _).le
  have hq := h.external hf hi hj
  have hprod := mul_le_mul hp hq (counted_nonneg g v hv _ _ _ _)
    ((counted_nonneg g w hw _ _ _ _).trans hp)
  refine (mul_le_mul_of_nonneg_left hprod (mul_nonneg (hw i) (hw j))).trans ?_
  have hm := mul_le_mul_of_nonneg_right (mass_mul_le g v w hv hw)
    (Nat.cast_nonneg (α := ℝ) (d+2).factorial)
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (R.value_nonneg p n s t))
    (mul_nonneg (mul_nonneg (R.rate_nonneg hw i) (R.rate_nonneg hw j)) (R.nonneg j i))
  refine le_trans (le_of_eq ?_) ht
  unfold Units.rate
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control

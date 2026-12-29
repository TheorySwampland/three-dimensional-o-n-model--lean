module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the largest summand from the two-point terms in
a positive moment. The diagonal cost is independent of the number
of sites, including at odd exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Color

open Finset

variable {I : Type} [DecidableEq I] {p : ℕ} {D : ℝ} {x : I → ℝ}

omit [DecidableEq I] in
private theorem largest (s : Finset I) (hD : (s.card:ℝ) ≤ D) (y : ℝ)
    (hy : 0 ≤ y) (hm : ∀ i ∈ s, x i ≤ y) : ∑ i ∈ s, x i ≤ D*y := by
  refine (sum_le_card_nsmul _ _ y hm).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hD hy

private theorem pair_cost {X Y : ℝ} (p : ℕ) (hX : 0 ≤ X) (h : X ≤ D*Y) :
    (D*X)^(2*p) ≤ D^(3*p) * (X^p * Y^p) := by
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (sq_nonneg _)
  calc
    _ = (D^2 * X) * X := by ring
    _ ≤ (D^2 * X) * (D*Y) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private theorem estimate (s : Finset I) (hp : 0 < p) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hD : (s.card:ℝ) ≤ D) (w : ℝ → ℝ) (M : ℝ)
    (hw : ∀ X : ℝ, 0 ≤ X → 0 ≤ w X) (hM : 0 ≤ M)
    (hpair : ∀ X Y : ℝ, 1 ≤ D → 0 ≤ X → 0 ≤ Y → X ≤ D*Y →
      (D*X)^p ≤ M * (w X * w Y)) :
    (∑ i ∈ s, x i)^p ≤
      (2:ℝ)^p * ∑ i ∈ s, (x i)^p +
      M * ∑ i ∈ s, ∑ j ∈ s.erase i, w (x i) * w (x j) := by
  have hsum := sum_nonneg hx
  have hdiag := sum_nonneg (s := s) (fun i hi => pow_nonneg (hx i hi) p)
  have hpairs (i) (hi : i ∈ s) : 0 ≤ ∑ j ∈ s.erase i, w (x i) * w (x j) :=
    sum_nonneg fun j hj => mul_nonneg (hw _ (hx i hi)) (hw _ (hx j (mem_of_mem_erase hj)))
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [hp.ne']
  have hD₁ : 1 ≤ D := le_trans (by exact_mod_cast card_pos.mpr hs) hD
  obtain ⟨i,hi,hmax⟩ := exists_max_image s x hs
  by_cases hh : ∑ j ∈ s, x j ≤ 2*x i
  · refine (pow_le_pow_left₀ hsum hh p).trans ?_
    rw [mul_pow]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (single_le_sum (fun j hj => pow_nonneg (hx j hj) _) hi)
        (by positivity)) (mul_nonneg hM (sum_nonneg hpairs))
  have ht : x i < ∑ j ∈ s.erase i, x j := by
    linarith only [add_sum_erase _ x hi,lt_of_not_ge hh]
  have hn : (s.erase i).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at ht
    exact ht.not_ge (hx i hi)
  obtain ⟨j,hj,hy⟩ := exists_max_image (s.erase i) x hn
  have hcard : ((s.erase i).card:ℝ) ≤ D :=
    le_trans (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) hD
  have hb := ht.le.trans (largest (s.erase i) hcard (x j) (hx j (mem_of_mem_erase hj)) hy)
  refine (pow_le_pow_left₀ hsum (largest s hD (x i) (hx i hi) hmax) _).trans ?_
  refine (hpair _ _ hD₁ (hx i hi) (hx j (mem_of_mem_erase hj)) hb).trans
    (le_add_of_nonneg_of_le (mul_nonneg (by positivity) hdiag)
      (mul_le_mul_of_nonneg_left ?_ hM))
  exact le_trans (single_le_sum (fun k hk => mul_nonneg (hw _ (hx i hi))
    (hw _ (hx k (mem_of_mem_erase hk)))) hj) (single_le_sum hpairs hi)

theorem moment_sum (s : Finset I) (hp : 0 < p) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hD : (s.card:ℝ) ≤ D) :
    (∑ i ∈ s, x i)^(2*p) ≤
      (2:ℝ)^(2*p) * ∑ i ∈ s, (x i)^(2*p) +
      D^(3*p) * ∑ i ∈ s, ∑ j ∈ s.erase i, (x i)^p * (x j)^p := by
  have hD₀ : 0 ≤ D := (Nat.cast_nonneg _).trans hD
  exact estimate s (by positivity : 0 < 2*p) hx hD (fun X => X^p) (D^(3*p))
    (fun X h => pow_nonneg h _) (by positivity) (fun _ _ _ hX _ h => pair_cost p hX h)

theorem moment [Fintype I] (hp : 0 < p) (hx : ∀ i, 0 ≤ x i) (hD : (Fintype.card I:ℝ) ≤ D) :
    (∑ i, x i)^(2*p) ≤
      (2:ℝ)^(2*p) * ∑ i, (x i)^(2*p) +
      D^(3*p) * ∑ i, ∑ j ∈ univ.erase i, (x i)^p * (x j)^p :=
  moment_sum univ hp (fun i _ => hx i) (by simpa only [card_univ] using hD)

private theorem root_cost {X Y : ℝ} (p : ℕ) (hD : 1 ≤ D) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (h : X ≤ D*Y) :
    (D*X)^p ≤ D^(2*p) * (Real.sqrt (X^p) * Real.sqrt (Y^p)) := by
  have hD₀ := zero_le_one.trans hD
  have hxy : X ≤ D^2 * Y :=
    h.trans (mul_le_mul_of_nonneg_right (by simpa only [sq] using le_mul_of_one_le_right hD₀ hD) hY)
  have hs : Real.sqrt (X^p) ≤ D^p * Real.sqrt (Y^p) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity),
      ← pow_mul,mul_comm p, pow_mul,← mul_pow]
    exact pow_le_pow_left₀ hX hxy p
  calc
    _ = D^p * Real.sqrt (X^p) * Real.sqrt (X^p) := by
      rw [mul_assoc,← sq,Real.sq_sqrt (by positivity),mul_pow]
    _ ≤ D^p * Real.sqrt (X^p) * (D^p * Real.sqrt (Y^p)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [mul_comm 2 p,pow_mul]; ring

theorem moment_root_sum (s : Finset I) (hp : 0 < p) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hD : (s.card:ℝ) ≤ D) :
    (∑ i ∈ s, x i)^p ≤ (2:ℝ)^p * ∑ i ∈ s, (x i)^p +
      D^(2*p) * ∑ i ∈ s, ∑ j ∈ s.erase i, Real.sqrt ((x i)^p) * Real.sqrt ((x j)^p) := by
  have hD₀ : 0 ≤ D := (Nat.cast_nonneg _).trans hD
  exact estimate s hp hx hD (fun X => Real.sqrt (X^p)) (D^(2*p))
    (fun _ _ => Real.sqrt_nonneg _) (by positivity) (fun _ _ => root_cost p)

theorem moment_root [Fintype I] (hp : 0 < p) (hx : ∀ i, 0 ≤ x i)
    (hD : (Fintype.card I:ℝ) ≤ D) :
    (∑ i, x i)^p ≤ (2:ℝ)^p * ∑ i, (x i)^p +
      D^(2*p) * ∑ i, ∑ j ∈ univ.erase i, Real.sqrt ((x i)^p) * Real.sqrt ((x j)^p) :=
  moment_root_sum univ hp (fun i _ => hx i) (by simpa only [card_univ] using hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Color
end

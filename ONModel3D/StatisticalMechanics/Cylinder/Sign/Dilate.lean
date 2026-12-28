module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Cone
import Mathlib.Tactic

/-! A one-step lower bound from an upper bound after many dilations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

theorem Triple.step {a b c u : ℝ} (h : Triple a b c) (hu : 0 < u) (hab : u * a < b) :
    u * b < c := by
  linarith only [h u 1 hu.le zero_le_one, mul_lt_mul_of_pos_left hab hu]

variable [DecidableEq I] {x : I → ℝ}

/-- Change the amplitudes on a finite set by an exponential factor. -/
def dilate (S : Finset I) (t : ℝ) (x : I → ℝ) (i : I) :=
  if i ∈ S then Real.exp t * x i else x i

theorem dilate_nonneg (S : Finset I) (t : ℝ) (hx : 0 ≤ x) : 0 ≤ dilate S t x := by
  intro i
  unfold dilate
  split
  exacts [mul_nonneg (Real.exp_pos _).le (hx i), hx i]

theorem dilate_mono (S : Finset I) {t u : ℝ} (htu : t ≤ u) (hx : 0 ≤ x) :
    dilate S t x ≤ dilate S u x := by
  intro i
  unfold dilate
  split
  exacts [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htu) (hx i), le_rfl]

@[simp] theorem dilate_zero (S : Finset I) (x : I → ℝ) : dilate S 0 x = x := by
  funext i
  simp [dilate]

theorem dilate_dilate (S : Finset I) (t u : ℝ) (x : I → ℝ) :
    dilate S t (dilate S u x) = dilate S (t + u) x := by
  funext i
  by_cases hi : i ∈ S <;> simp [dilate, hi, Real.exp_add, mul_assoc]

theorem middle_dilate (S : Finset I) (hx : 0 ≤ x) {a b c : ℝ} (h : a + c = b + b) :
    Middle (dilate S a x) (dilate S b x) (dilate S c x) := by
  refine ⟨dilate_nonneg _ _ hx, dilate_nonneg _ _ hx, dilate_nonneg _ _ hx, ?_⟩
  intro i
  by_cases hi : i ∈ S
  · simp only [dilate, hi, ite_true]
    rw [mul_mul_mul_comm, ← Real.exp_add, h, Real.exp_add, mul_pow, sq, sq]
  simp [dilate, hi, sq]

theorem Cone.previous {f : (I → ℝ) → ℝ} (hf : Cone f) (S : Finset I) (hx : 0 ≤ x)
    {δ u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 0 < n)
    (h : f (dilate S (n * δ) x) ≤ u^n * f x) :
    f x ≤ u * f (dilate S (-δ) x) := by
  by_contra! hbad
  let g := fun k : ℕ => f (dilate S (k * δ) x)
  have hg : g 0 = f x := by simp [g]
  have hs (k : ℕ) : u * g k < g (k + 1) := by
    induction k with
    | zero =>
      rw [hg]
      simpa [g] using (hf.middle (middle_dilate S hx
        (show -δ + δ = 0 + 0 by ring))).step hu (by simpa using hbad)
    | succ k ih =>
      exact (hf.middle (middle_dilate S hx
        (show (k : ℝ) * δ + ((k + 1 + 1 : ℕ) : ℝ) * δ =
          ↑(k + 1 : ℕ)*δ + ↑(k + 1 : ℕ)*δ by push_cast; ring))).step hu ih
  have hp (k : ℕ) : u^k * f x ≤ g k := by
    induction k with
    | zero => simp [hg]
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hu.le).trans (hs k).le
  cases n with
  | zero => exact (lt_irrefl _) hn
  | succ k =>
    rw [pow_succ', mul_assoc] at h
    exact (hs k).not_ge (h.trans (mul_le_mul_of_nonneg_left (hp k) hu.le))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end

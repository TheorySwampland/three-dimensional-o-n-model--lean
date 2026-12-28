module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed.Test
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Build simultaneous local-size controls from individual orders of
the unscaled density and individual orders of the separation defect.
There is no requirement on the size of the full-prefix density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed

open PowerSeries Finset Filter Real
open Meet.Sparse

variable {H : History}

/-- Components of a single local row. The extra slot includes the
unit and the empty initial record. -/
def Axis.slot (v : Axis H) (x : H.law.Ω) : Option ℕ → Fin 3 → Direction
  | none, 0 => 1
  | none, 1 => (v.rows x).full 0
  | none, 2 => 0
  | some i, 0 => (v.rows x).defect i
  | some i, 1 => (v.rows x).added i
  | some i, 2 => (v.rows x).near i

theorem Axis.row_sum (v : Axis H) (x : H.law.Ω) (i : Option ℕ) (m : ℕ) :
    (v.rows x).row realNorm m 1 i =
      ∑ j : Fin 3, ∑ d ∈ range (m+1), |coeff d (v.slot x i j)| := by
  have he (f : Direction) :
      (∑ d ∈ range (m+1), |coeff d f|) = radius realNorm m 1 f := by
    simp [radius_eq]
  simp only [he, Fin.sum_univ_three]
  cases i <;> simp [Thread.Chain.row, slot]

theorem Axis.row_moment {v : Axis H} {m p : ℕ} {K : ℝ} {i : Option ℕ}
    (h : ∀ j : Fin 3, ∀ d ∈ range (m+1),
      ∑ x ∈ H.law.atoms, H.law.q x * |coeff d (v.slot x i j)| ^ p ≤ K) :
    ∑ x ∈ H.law.atoms, H.law.q x * (v.rows x).row realNorm m 1 i ^ p ≤
      (3:ℝ)^(p+1) * (m+1:ℝ)^(p+1) * K := by
  have hm := sum_moment H.law.right (univ_nonempty (α := Fin 3))
    (fun x j => ∑ d ∈ range (m+1), |coeff d (v.slot x i j)|)
    (fun _ _ _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun j _ =>
      sum_moment H.law.right nonempty_range_add_one
        (fun x d => |coeff d (v.slot x i j)|) (fun _ _ _ _ => abs_nonneg _) (h j))
  simpa only [row_sum, card_univ, Fintype.card_fin, card_range, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat, mul_assoc] using hm

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {F : ι → History}
    {v : ∀ s, Axis (F s)} {B : ℕ}

/-- The assumptions are on the original expansion, before rescaling
by a. The real endpoint has only an ordinary mass bound. -/
structure Source (l : Filter ι) (a : ι → ℝ) (F : ι → History)
    (v : ∀ s, Axis (F s)) (B : ℕ) : Prop where
  length : ∀ᶠ s in l, ((F s).length : ℝ) ≤ Meet.window a s ^ B
  mass : ∀ᶠ s in l, (∑ x ∈ (F s).law.atoms, (F s).law.p x ≤ 1) ∧
    (∑ x ∈ (F s).law.atoms, (F s).law.q x ≤ 1)
  normalized : ∀ᶠ s in l, ∀ x ∈ (F s).law.atoms, ((v s).rows x).Normalized (F s).length
  coefficient : ∀ d p : ℕ, ∀ᶠ s in l, ∀ i ∈ (range (F s).length).insertNone, ∀ j : Fin 3,
    ∑ x ∈ (F s).law.atoms, (F s).law.q x * |coeff d ((v s).slot x i j)| ^ p ≤ (√(√(a s)))⁻¹
  separation : ∀ d A : ℕ, ∀ᶠ s in l, ∀ i < (F s).length,
    ∑ x ∈ (F s).law.atoms, (F s).law.q x * |coeff d (((v s).rows x).defect i)| ≤ a s ^ A

theorem Source.rows (h : Source l a F v B) (ha : Meet.PositiveScale l a) (m p : ℕ) :
    ∀ᶠ s in l, Thread.Rows (F s).law.atoms (F s).law.q (v s).rows
      realNorm (F s).length m 1 p (√(a s))⁻¹ := by
  let K := (3:ℝ)^(p+1) * (m+1:ℝ)^(p+1)
  have ht := ha.zero.sqrt.sqrt.const_mul K
  rw [sqrt_zero, sqrt_zero, mul_zero] at ht
  have hc := (eventually_all_finset (range (m+1))).mpr fun d _ => h.coefficient d p
  filter_upwards [ha.pos, ht.eventually_le_const zero_lt_one, hc] with s hs hu hm
  intro i hi
  refine (Axis.row_moment (m := m) (p := p)
    (fun j d hd => hm d hd i hi j)).trans ?_
  have h₀ := sqrt_pos.mpr (sqrt_pos.mpr hs)
  change K * (√(√(a s)))⁻¹ ≤ _
  rw [← div_eq_mul_inv, div_le_iff₀ h₀]
  have hx : (√(a s))⁻¹ * √(√(a s)) = (√(√(a s)))⁻¹ := by
    rw [← sq_sqrt (sqrt_nonneg (a s)), Real.sqrt_sq h₀.le, ← inv_pow, sq, mul_assoc,
      inv_mul_cancel₀ h₀.ne', mul_one]
  rw [hx, ← one_div, le_div_iff₀ h₀]
  exact hu

theorem Source.loss (h : Source l a F v B) (ha : Meet.PositiveScale l a) (m A : ℕ) :
    ∀ᶠ s in l, ∀ i < (F s).length, ∑ x ∈ (F s).law.atoms, (F s).law.q x *
      radius realNorm m 1 (((v s).rows x).defect i) ≤ a s ^ A := by
  have he := (eventually_all_finset (range (m+1))).mpr fun d _ => h.separation d (A+1)
  have ht := ha.zero.const_mul (m+1:ℝ)
  rw [mul_zero] at ht
  filter_upwards [ha.pos, he, ht.eventually_le_const zero_lt_one] with s hs hx hu i hi
  simp only [radius_eq, abs_one, one_pow, mul_one, realNorm_eq, mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (fun d hd => hx d hd i hi)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg hs.le _) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed

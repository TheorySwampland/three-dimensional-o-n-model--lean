module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Velocity

/-! Endpoint comparisons with arbitrary nonnegative original radii.
The terminal slope vanishes at a missing terminal edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {u v : E → V} {α T : Side E → ℝ} {t : E → ℝ} {s : ℝ} {i : Side E}

theorem K_vanish (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s) (hT : Pos T)
    (hi : α i = 0) : K u v α t s T i = 0 := by
  let J := strength α s T
  have hz : J (k i) = 0 := by unfold J; rw [strength_k, hi, zero_mul]
  have he (x : ℝ) : Arrow.scale J (Pi.single (k i) 1) x = J := by
    ext e
    by_cases he : e = k i
    · rw [he, Arrow.scale, hz, zero_mul]
    rw [Arrow.scale, Pi.single_eq_of_ne he, mul_zero, Real.exp_zero, mul_one]
  have hh := Arrow.deriv_F_single (src u v) (dst V)
    (J := J) (strength_nonneg ha hs hT.nonneg) (bias t) (k i) 0
  simp_rw [he] at hh
  exact hh.unique (hasDerivAt_const _ _)

theorem terminal_vanish (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s) (hT : Pos T)
    (hi : α i = 0) : terminal u v α t s T i = 0 := by
  rw [terminal, K_vanish u v ha t hs hT hi, K_vanish u v ha 0 hs hT hi, sub_zero]

theorem K_compare (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s) (hT : Pos T)
    (hi : T i ∈ Set.Icc (1/2:ℝ) 2) {r : ℝ} (hr : r ∈ Set.Icc (1/2:ℝ) 2) :
    K u v α t s (Function.update T i r) i ≤ 256 * K u v α t s T i := by
  have hr₀ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hr.1
  have he : r / T i ∈ Set.Icc (1/4:ℝ) 4 :=
    ⟨(le_div_iff₀ (hT i)).mpr (by linarith only [hr.1, hi.2]),
      (div_le_iff₀ (hT i)).mpr (by linarith only [hr.2,hi.1])⟩
  rw [K, strength_update α s hT i hr₀, ← Real.log_div hr₀.ne' (hT i).ne']
  exact (link u v i).factor (off _ _) (strength_nonneg ha hs hT.nonneg) _
    (strength_c_pos α hs hT i) he

theorem strong (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s) (hT : Pos T)
    (hc : (512:ℝ)^4 ≤ T i / s) (hh : α i * T i ≤ (T i/s) ^ (1/4:ℝ)) :
    0 ≤ central u v α t s T i ∧ central u v α t s T i ≤ terminal u v α t s T i ∧
      1/256 * min (terminal u v α t s T i) (T i/s) - 20*Real.exp (-Real.sqrt (T i/s)) ≤
        terminal u v α t s T i - central u v α t s T i := by
  rcases (show 0 ≤ α i from ha i).eq_or_lt with hi | hi
  · have hz := terminal_vanish u v ha t hs hT hi.symm
    have hc' := central_nonneg u v ha t hs hT.nonneg i
    have hu := central_le u v ha t hs hT.nonneg
      (show α i * T i ≤ T i / s by rw [← hi, zero_mul]; exact (div_pos (hT i) hs).le)
    refine ⟨hc', hu, ?_⟩
    rw [hz, min_eq_left (div_pos (hT i) hs).le]
    linarith only [hu, hz, Real.exp_pos (-Real.sqrt (T i / s))]
  rw [terminal_eq, central_eq]
  exact (link u v i).estimate (off _ _) (strength_nonneg ha hs hT.nonneg) _
    (mul_pos hi (hT i)) hc hh

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Definition

/-! Incidence, strengths and angular monotonicity on the subdivided graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

theorem off (u v : E → V) (a : Bond E) : src u v a ≠ dst V a := by
  rcases a with ⟨i, _ | _⟩ <;> simp [src, dst]

theorem link (u v : E → V) (i : Side E) : Strand.Link (src u v) (dst V) (k i) (c i) := by
  refine ⟨by simp [k, c], .inr (.inr i), ?_⟩
  rintro ⟨j, _ | _⟩ <;> simp [src, dst, k, c]

theorem bias_zero : bias (0 : E → ℝ) = 0 := by ext a; simp [bias]

theorem bias_mul (t : E → ℝ) (x : ℝ) :
    bias (fun e => x*t e) = fun a => x*bias t a := by
  ext a
  simp [bias, mul_ite]

theorem strength_k (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ) (i : Side E) :
    strength α s T (k i) = α i * T i := rfl

theorem strength_c (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ) (i : Side E) :
    strength α s T (c i) = T i / s := rfl

variable {α T : Side E → ℝ} {s : ℝ}

theorem Pos.nonneg (hT : Pos T) : 0 ≤ T := fun i => (hT i).le

theorem Pos.update [DecidableEq E] (hT : Pos T) (i : Side E) {y : ℝ} (hy : 0 < y) :
    Pos (Function.update T i y) := by
  intro j
  by_cases hj : j = i
  · rwa [hj, Function.update_self]
  · rw [Function.update_of_ne hj]; exact hT _

theorem strength_nonneg (ha : 0 ≤ α) (hs : 0 < s) (hT : 0 ≤ T) (a : Bond E) :
    0 ≤ strength α s T a := by
  unfold strength
  split
  · exact mul_nonneg (ha _) (hT _)
  · exact div_nonneg (hT _) hs.le

theorem strength_c_pos (α : Side E → ℝ) (hs : 0 < s) (hT : Pos T) (i : Side E) :
    0 < strength α s T (c i) := div_pos (hT _) hs

variable [Fintype V] [Fintype E]

theorem gain_eq (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : 0 ≤ T) :
    gain u v α t s T = logZ u v α t s T - logZ u v α 0 s T := by
  rw [gain, logZ, logZ, bias_zero, Arrow.gain_eq _ _ (strength_nonneg ha hs hT)]

theorem gain_nonneg (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s) (hT : 0 ≤ T) :
    0 ≤ gain u v α t s T :=
  Moderate.Exchange.tableGain_nonneg (strength_nonneg ha hs hT) _ _

theorem gain_double (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s) (hT : 0 ≤ T) :
    4 * gain u v α t s T ≤ gain u v α (fun e => 2*t e) s T := by
  rw [gain, gain, bias_mul]
  exact Moderate.Exchange.tableGain_double (strength_nonneg ha hs hT) _ _

theorem density_pos (u v : E → V) (α : Side E → ℝ) (t : E → ℝ)
    (s : ℝ) (T : Side E → ℝ) : 0 < density u v α t s T := Real.exp_pos _

theorem density_gain (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : 0 ≤ T) :
    density u v α t s T = density u v α 0 s T * Real.exp (gain u v α t s T) := by
  rw [gain_eq u v ha t hs hT, density, density, ← Real.exp_add]
  congr 1
  ring

theorem density_eq (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) :
    density u v α t s T =
      (∏ i, T i / s * Real.exp (-(T i ^ 2 + 1) / (2*s) - s*α i ^ 2/2)) *
        Z (src u v) (dst V) (strength α s T) (bias t) 1 := by
  rw [density, Real.exp_add, logZ, F, Real.exp_log (Arrow.Z_pos _ _
    (strength_nonneg ha hs hT.nonneg) _), Real.exp_sum]
  refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
  rw [logRadial, show ∀ x y z : ℝ, x-y-z = x + (-y-z) by intros; ring, Real.exp_add,
    Real.exp_log (div_pos (hT _) hs), neg_div]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end

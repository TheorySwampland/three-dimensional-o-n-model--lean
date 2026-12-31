module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Window.Box
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Wick

/-! The nonnegative family indexed only by box size and degree. Its
members contain all positions of the k positive and k negative legs.
Repeated sites and coincident opposite legs keep their multiplicities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Window

open PhaseDiagram Synchronous QuantumFieldTheory.SpinField
open NonGaussian.Threshold (free_boundary beta_pos boxSum_pos twoPoint_nonneg)
open NonGaussian.Bridge.Arm (readCharge_one)

abbrev Tuple (d R k : ℕ) := Fin k → ↥(box (side d R))

variable {d R k : ℕ} {β : ℝ}

def charge (P N : Tuple d R k) : XY.Charge Site :=
  Wick.leg Subtype.val P / Wick.leg Subtype.val N

def plain (d R k : ℕ) : Reading :=
  ∑ P : Tuple d R k, ∑ N : Tuple d R k, cosine (charge P N)

def uniform (d R k : ℕ) : Reading := (factor R k)⁻¹ • plain d R k

def family (j : ℕ × ℕ) (n : ℕ) : Reading := uniform j.1 (2^n) j.2

theorem uniform_test (d R k : ℕ) : IsTest (uniform d R k) :=
  .smul (by unfold factor; positivity)
    (.sum _ fun _ _ => .sum _ fun _ _ => .cosine _)

theorem family_test (j : ℕ × ℕ) (n : ℕ) : IsTest (family j n) := uniform_test ..

private theorem aligned (p : XY.Charge Site) : cosine p XY.aligned = 1 := by
  have he : XY.points Site XY.aligned = 1 := by funext x; exact XY.point_axis
  rw [cosine_apply, he, map_one]
  simp [XY.re]

theorem uniform_aligned (d k : ℕ) (hR : 0 < R) :
    uniform d R k XY.aligned ≤ (size d ^ 2)^k := by
  rw [uniform, ContinuousMap.smul_apply, smul_eq_mul, inv_mul_le_iff₀ (factor_pos hR k)]
  simp only [plain, ContinuousMap.sum_apply, aligned, Finset.sum_const, Finset.card_univ,
    Tuple, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, mul_one,
    Nat.cast_pow]
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (card_upper d hR) k
  refine (mul_self_le_mul_self (by positivity) h).trans_eq ?_
  unfold factor
  ring

private theorem mean_plain (d R k : ℕ) (β : ℝ) :
    mean (plain d R k) β =
      ∑ P : Tuple d R k, ∑ N : Tuple d R k, Wick.value β Subtype.val P N := by
  simp only [mean, plain, map_sum]
  rfl

private theorem step (d R k : ℕ) (hβ : 0 ≤ β) :
    mean (plain d R (k+1)) β ≤ ((k+1:ℕ) : ℝ) *
      (∑ a : ↥(box (side d R)), ∑ b : ↥(box (side d R)),
        spinTwoPoint (XY.freeState β) (b.val - a.val)) * mean (plain d R k) β := by
  rw [mean_plain, mean_plain]
  let f (a b : ↥(box (side d R))) := spinTwoPoint (XY.freeState β) (b.val - a.val)
  let g (P N : Tuple d R k) := Wick.value β Subtype.val P N
  let t (j : Fin (k+1)) (P N : Tuple d R (k+1)) :=
    f (P 0) (N j) * g (P ∘ Fin.succ) (N ∘ j.succAbove)
  have hu (P N : Tuple d R (k+1)) :
      Wick.value β Subtype.val P N ≤ ∑ j, t j P N := by
    refine (Wick.exchange Subtype.val hβ P N).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ => mul_comm ..
  refine (Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun N _ => hu P N).trans_eq ?_
  have he (j : Fin (k+1)) : (∑ P, ∑ N, t j P N) = (∑ a, ∑ b, f a b) * ∑ P, ∑ N, g P N :=
    Wick.remove j f g
  simp_rw [show ∀ P, (∑ N, ∑ j, t j P N) = ∑ j, ∑ N, t j P N from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc, f, g]

variable [NonGaussian.IsBoundaryPhase β]

theorem plain_bound (d R k : ℕ) :
    mean (plain d R k) β ≤ (k.factorial:ℝ) * (∑ a : ↥(box (side d R)),
      ∑ b : ↥(box (side d R)), spinTwoPoint (XY.freeState β) (b.val - a.val))^k := by
  induction k with
  | zero => simp [mean_plain, Tuple, Wick.value, Wick.leg, readCharge_one]
  | succ k ih =>
    refine (step d R k (beta_pos (β := β)).le).trans
      ((mul_le_mul_of_nonneg_left ih (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg
        fun _ _ => Finset.sum_nonneg fun _ _ => twoPoint_nonneg (free_boundary (β := β)) _))).trans_eq ?_)
    simp only [NonGaussian.Threshold.twoPoint_eq, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

/-- The susceptibility at radius R is enough even for a larger support. -/
theorem uniform_mean (d k : ℕ) (hR : 0 < R) :
    mean (uniform d R k) β ≤
      ((k.factorial:ℝ) * (size d * spread d)^k) * scale β R k := by
  rw [uniform, mean, map_smul, smul_eq_mul, inv_mul_le_iff₀ (factor_pos hR k)]
  have hp := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    (show 0 ≤ spinTwoPoint (XY.freeState β) _ from
      twoPoint_nonneg (free_boundary (β := β)) _)) (pair_le (β := β) d hR) k
  refine (plain_bound (β := β) d R k).trans
    ((mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg k.factorial)).trans_eq ?_)
  unfold factor scale
  rw [div_pow, mul_pow, mul_pow]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Window
end

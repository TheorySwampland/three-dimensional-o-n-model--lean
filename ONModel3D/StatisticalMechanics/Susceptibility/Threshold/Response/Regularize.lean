module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Local

/-! A constant of arbitrarily small dyadic order gives a strictly
positive denominator without changing a single marked covariance.
This keeps the detecting magnetic test itself throughout the argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response

open Filter MeasureTheory Set PhaseDiagram Synchronous
open QuantumFieldTheory.SpinField.NonGaussian.Dipole (local_charge)

variable {X : Reading} {a b β : ℝ}

theorem mean_nonneg (hX : IsTest X) (hβ : 0 ≤ β) : 0 ≤ mean X β := by
  induction hX with
  | zero => simp [mean]
  | add _ _ ih ij => rw [mean, map_add]; exact add_nonneg ih ij
  | smul hc _ ih => rw [mean, map_smul, smul_eq_mul]; exact mul_nonneg hc ih
  | cosine p => exact (local_charge p).nonneg hβ

theorem test_one : IsTest 1 := by
  have h : cosine 1 = 1 := by ext; simp [cosine_apply, XY.re]
  exact h ▸ IsTest.cosine 1

/-- The inverse length is `2⁻ⁿ`, and the exponent `k` may be chosen
after the common inverse temperature. -/
def offset (b : ℝ) (k n : ℕ) (X : Reading) : ℝ :=
  (1 + mean X b) / 2 ^ (k * n)

def adjusted (b : ℝ) (k n : ℕ) (X : Reading) : Reading :=
  X + offset b k n X • (1 : Reading)

theorem offset_pos (hX : IsTest X) (hb : 0 ≤ b) (k n : ℕ) : 0 < offset b k n X :=
  div_pos (add_pos_of_pos_of_nonneg one_pos (mean_nonneg hX hb)) (by positivity)

theorem mean_adjusted (b β : ℝ) (k n : ℕ) (X : Reading) :
    mean (adjusted b k n X) β = mean X β + offset b k n X := by
  rw [adjusted, mean, map_add, map_smul, E_one, smul_eq_mul, mul_one]
  rfl

theorem raw_adjusted (b β : ℝ) (k n : ℕ) (X : Reading) (B : Finset LatticeBond) :
    raw (adjusted b k n X) β B = raw X β B := by
  rw [adjusted, raw_add, raw_smul]
  simp [raw, cov, E_one]

theorem adjusted_pos (hX : IsTest X) (hb : 0 ≤ b) (hβ : 0 ≤ β) (k n : ℕ) :
    0 < mean (adjusted b k n X) β := by
  rw [mean_adjusted]
  exact add_pos_of_nonneg_of_pos (mean_nonneg hX hβ) (offset_pos hX hb k n)

private theorem adjusted_ratio (hX : IsTest X) (ha : 0 ≤ a) (hb : 0 ≤ b) (k n : ℕ) :
    mean (adjusted b k n X) b / mean (adjusted b k n X) a ≤ 2 ^ (k*n+1) := by
  rw [div_le_iff₀ (adjusted_pos hX hb ha k n), mean_adjusted, mean_adjusted, pow_succ]
  have hp : 1 ≤ (2:ℝ) ^ (k*n) := one_le_pow₀ (by norm_num)
  have h₁ : mean X b ≤ 2 ^ (k*n) * offset b k n X := by
    rw [offset, mul_div_cancel₀ _ (by positivity : (2:ℝ) ^ (k*n) ≠ 0)]
    exact le_add_of_nonneg_left zero_le_one
  have h₂ := mul_le_mul_of_nonneg_right hp (offset_pos hX hb k n).le
  have h₃ := mul_nonneg (zero_le_one.trans hp) (mean_nonneg hX ha)
  linarith only [h₁, h₂, h₃]

theorem controlled_adjusted {Y : ℕ → Reading} (hY : ∀ n, IsTest (Y n))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    Controlled a b (fun n => adjusted b k n (Y n)) := by
  refine ⟨((k : ℝ) + 1) * Real.log 2, Eventually.of_forall fun n => ?_⟩
  refine ⟨(hY n).add (.smul (offset_pos (hY n) hb k n).le test_one),
    adjusted_pos (hY n) hb ha k n, ?_⟩
  have h := Real.log_le_log
    (div_pos (adjusted_pos (hY n) hb hb k n) (adjusted_pos (hY n) hb ha k n))
    (adjusted_ratio (hY n) ha hb k n)
  refine h.trans ?_
  rw [Real.log_pow, mul_right_comm]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]

/-- Simultaneous estimates for all test sequences and for every
polynomial order of the regularization. -/
def Regular {ι : Type*} (Y : ι → ℕ → Reading) (b β : ℝ) : Prop :=
  ∀ i k, ∀ᶠ n in atTop, ∀ B : Finset LatticeBond,
    raw (Y i n) β B ≤ (n + 1 : ℝ) ^ 3 * (mean (Y i n) β + offset b k n (Y i n))

variable {ι : Type*} [Countable ι] {Y : ι → ℕ → Reading}

theorem ae_regular (ha : 0 ≤ a) (hab : a ≤ b) (hY : ∀ i n, IsTest (Y i n)) :
    ∀ᵐ β ∂volume.restrict (Ioo a b), Regular Y b β := by
  let Z (j : ι × ℕ) (n : ℕ) := adjusted b j.2 n (Y j.1 n)
  have hb := ha.trans hab
  have hZ (j : ι × ℕ) : Controlled a b (Z j) := controlled_adjusted (hY j.1) ha hb j.2
  filter_upwards [ae_rate_le ha hab hZ, ae_restrict_mem measurableSet_Ioo] with β h hβ i k
  filter_upwards [h (i,k)] with n hn B
  have hu := (div_le_iff₀ (adjusted_pos (hY i n) hb (ha.trans hβ.1.le) k n)).mp (hn B)
  rwa [raw_adjusted, mean_adjusted] at hu

theorem exists_regular (ha : 0 ≤ a) (hab : a < b) (hY : ∀ i n, IsTest (Y i n)) :
    ∃ β ∈ Ioo a b, Regular Y b β := by
  have : (ae (volume.restrict (Ioo a b))).NeBot := ae_neBot.mpr (by
    intro h
    have hm := Measure.restrict_apply_univ (μ := volume) (Ioo a b)
    rw [h, FunLike.coe_zero, Pi.zero_apply, Real.volume_Ioo] at hm
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne hm)
  exact ((ae_restrict_mem measurableSet_Ioo).and (ae_regular ha hab.le hY)).exists

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response
end

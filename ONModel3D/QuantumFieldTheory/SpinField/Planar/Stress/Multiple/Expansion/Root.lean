module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Band
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quadratic recursion constructs the positive square root of
the square of a symmetric contraction on a real Hilbert space.
The construction preserves every commuting radial dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology RealInnerProductSpace NNReal

namespace Root

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def major : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 + major n ^ 2) / 2

theorem major_mem (n : ℕ) : major n ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => simp [major]
  | succ n ih =>
    rw [major]
    exact ⟨by positivity, by linarith only [pow_le_one₀ ih.1 ih.2 (n := 2)]⟩

theorem major_mono : Monotone major := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [major]
  nlinarith [sq_nonneg (major n - 1)]

def iterate (T : H →L[ℝ] H) : ℕ → (H →L[ℝ] H)
  | 0 => 0
  | n+1 => (1 / 2 : ℝ) • (T + iterate T n * iterate T n)

variable {T : H →L[ℝ] H}

theorem iterate_le (ht : ‖T‖ ≤ 1) (n : ℕ) : ‖iterate T n‖ ≤ major n := by
  induction n with
  | zero => simp [iterate, major]
  | succ n ih =>
    rw [iterate, major, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := (norm_add_le T (iterate T n * iterate T n)).trans
      (add_le_add ht ((norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) ih)))
    linarith only [h]

theorem iterate_diff (ht : ‖T‖ ≤ 1) {m n : ℕ} (hm : m ≤ n) :
    ‖iterate T n - iterate T m‖ ≤ major n - major m := by
  induction m generalizing n with
  | zero => simpa only [iterate, major, sub_zero] using iterate_le ht n
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have he := ih (show m ≤ n by omega)
      have hb : ‖iterate T n * iterate T n - iterate T m * iterate T m‖ ≤
          (major n - major m) * major n + major m * (major n - major m) := by
        rw [show iterate T n * iterate T n - iterate T m * iterate T m =
            (iterate T n - iterate T m) * iterate T n +
              iterate T m * (iterate T n - iterate T m) by
          rw [sub_mul, mul_sub, sub_add_sub_cancel]]
        refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
          ((norm_mul_le _ _).trans ?_))
        · exact mul_le_mul he (iterate_le ht _) (norm_nonneg _) ((norm_nonneg _).trans he)
        · exact mul_le_mul (iterate_le ht _) he (norm_nonneg _) (major_mem _).1
      simp only [iterate, major]
      rw [← smul_sub, add_sub_add_left_eq_sub, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith only [hb]

theorem iterate_cauchy (ht : ‖T‖ ≤ 1) : CauchySeq (iterate T) := by
  have hb : BddAbove (Set.range major) := ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact (major_mem n).2⟩
  have hh := (tendsto_atTop_ciSup major_mono hb).cauchySeq
  rw [Metric.cauchySeq_iff] at hh ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hh ε hε
  refine ⟨N, ?_⟩
  have hw {m n : ℕ} (hm : N ≤ m) (hn : N ≤ n) (he : m ≤ n) :
      dist (iterate T n) (iterate T m) < ε := by
    rw [dist_eq_norm]
    exact (iterate_diff ht he).trans_lt
      ((le_abs_self _).trans_lt (by simpa only [Real.dist_eq] using hN n hn m hm))
  intro m hm n hn
  rcases le_total n m with h | h
  · exact hw hn hm h
  · rw [dist_comm]; exact hw hm hn h

theorem iterate_comm {A : H →L[ℝ] H} (ha : Commute A T) (n : ℕ) :
    Commute A (iterate T n) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate]
    show A * ((1 / 2 : ℝ) • _) = ((1 / 2 : ℝ) • _) * A
    rw [mul_smul_comm, smul_mul_assoc, (ha.add_right (ih.mul_right ih)).eq]

variable [CompleteSpace H]

theorem fixed (ht : ‖T‖ ≤ 1) :
    ∃ B : H →L[ℝ] H, ‖B‖ ≤ 1 ∧ B + B = T + B * B ∧
      ∀ A : H →L[ℝ] H, Commute A T → Commute A B := by
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete (iterate_cauchy ht)
  refine ⟨B, le_of_tendsto hB.norm (Eventually.of_forall fun n =>
    (iterate_le ht n).trans (major_mem _).2), ?_, ?_⟩
  · have h := ((hB.mul hB).const_add T).const_smul (1 / 2 : ℝ)
    have he : B = (1 / 2 : ℝ) • (T + B * B) :=
      tendsto_nhds_unique (hB.comp (tendsto_add_atTop_nat 1)) h
    conv_lhs => rw [← two_smul ℝ B, he, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  · intro A ha
    exact tendsto_nhds_unique (hB.const_mul A)
      ((hB.mul_const A).congr' (Eventually.of_forall fun n => (iterate_comm ha n).eq.symm))

omit [CompleteSpace H] in
theorem complement_le (S : H →L[ℝ] H) (hs : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫)
    (hn : ∀ x, ‖S x‖ ≤ ‖x‖) :
    ‖1 - S * S‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖x - S (S x)‖ ≤ 1 * ‖x‖
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, ← hs x (S x), real_inner_self_eq_norm_sq]
  linarith only [sq_nonneg ‖S x‖, pow_le_pow_left₀ (norm_nonneg _) (hn (S x)) 2]

theorem exists_root (S : H →L[ℝ] H) (hs : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫)
    (hn : ∀ x, ‖S x‖ ≤ ‖x‖) :
    ∃ P : H →L[ℝ] H, P * P = S * S ∧ (∀ x, 0 ≤ ⟪x, P x⟫) ∧
      ∀ A : H →L[ℝ] H, Commute A S → Commute A P := by
  obtain ⟨B, hB, he, hc⟩ := fixed (complement_le S hs hn)
  refine ⟨1 - B, ?_, ?_, ?_⟩
  · rw [sub_mul, one_mul, mul_sub, mul_one]
    calc
      _ = 1 + B * B - (B + B) := by abel
      _ = S * S := by rw [he]; abel
  · intro x
    change 0 ≤ ⟪x, x - B x⟫
    rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_nonneg, sq]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((B.le_of_opNorm_le hB x).trans_eq (one_mul _)) (norm_nonneg _))
  · intro A ha
    exact (Commute.one_right A).sub_right (hc A
      ((Commute.one_right A).sub_right (ha.mul_right ha)))

end Root

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end

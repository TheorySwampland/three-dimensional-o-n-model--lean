module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Coercion

/-! The weighted sum of the relative fourth-order deficits is controlled by
the weighted energy, arrival/radial.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {i : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {G : Site → ℝ} {ρ : ℝ}

theorem near_step (h0 : 0 < ρ) (h1 : ρ < 1) (k j : ℕ) :
    ρ * ρ ^ Nat.dist k j ≤ ρ ^ Nat.dist (k+1) j ∧ ρ * ρ ^ Nat.dist (k+1) j ≤ ρ ^ Nat.dist k j := by
  rw [← pow_succ', ← pow_succ']
  constructor <;> refine pow_le_pow_of_le_one h0.le h1.le ?_ <;> simp only [Nat.dist] <;> omega

theorem ratio_step {p p' a a' : ℝ} (h0 : 0 < ρ) (_h1 : ρ < 1) (ha : 0 < a) (ha' : 0 < a')
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (h2 : ρ * p ≤ p' ∧ ρ * p' ≤ p) (h3 : ρ * a ≤ a' ∧ ρ * a' ≤ a) :
    p' / a' ≤ (ρ⁻¹)^2 * (p / a) ∧ p / a ≤ (ρ⁻¹)^2 * (p' / a') := by
  have key {p p' a a' : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (h2 : ρ * p' ≤ p) (h3 : ρ * a ≤ a') :
      p' / a' ≤ (ρ⁻¹)^2 * (p / a) := by
    have h4 : p' ≤ ρ⁻¹ * p := by rwa [← div_eq_inv_mul, le_div_iff₀' h0]
    refine (div_le_div₀ (by positivity) h4 (by positivity) h3).trans_eq ?_
    field_simp
  exact ⟨key ha hp h2.2 h3.1, key ha' hp' h2.1 h3.2⟩

theorem abs_ratio_step {p q : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hp : 0 ≤ p)
    (h2 : q ≤ (ρ⁻¹)^2 * p ∧ p ≤ (ρ⁻¹)^2 * q) : |q - p| ≤ ((ρ⁻¹)^2 - 1) * p := by
  have hi : 1 ≤ (ρ⁻¹)^2 := one_le_pow₀ ((one_le_inv₀ h0).mpr h1.le)
  have h3 : ((ρ⁻¹)^2 - 1) * (p - q) ≤ ((ρ⁻¹)^2 - 1) * p ∨ q < 0 := by
    obtain h | h := lt_or_ge q 0
    · exact Or.inr h
    · exact Or.inl (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  rw [abs_le]
  obtain h3 | h3 := h3
  · constructor <;> nlinarith
  · nlinarith

namespace Kernel

theorem average_pos (h : Kernel G) (h0 : 0 < ρ) (h1 : ρ < 1) (k : ℕ) :
    0 < average ρ (scaled G) k := by
  obtain ⟨C,hC⟩ := h.abs_scaled
  exact (mul_pos (pow_pos h0 _) (h.scaled_pos k)).trans_le
    (le_average h0.le h1 (fun i => (h.scaled_pos i).le) hC k k)

theorem average_step (h : Kernel G) (h0 : 0 < ρ) (h1 : ρ < 1) (k : ℕ) :
    ρ * average ρ (scaled G) k ≤ average ρ (scaled G) (k+1) ∧
      ρ * average ρ (scaled G) (k+1) ≤ average ρ (scaled G) k := by
  obtain ⟨C,hC⟩ := h.abs_scaled
  have h2 := average_shift h0 h1 (fun i => (h.scaled_pos i).le) hC (k+1) k
  have h3 := average_shift h0 h1 (fun i => (h.scaled_pos i).le) hC k (k+1)
  rw [show Nat.dist (k+1) k = 1 by simp only [Nat.dist]; omega, pow_one] at h2
  rw [show Nat.dist k (k+1) = 1 by simp only [Nat.dist]; omega, pow_one] at h3
  exact ⟨h2,h3⟩

end Kernel

/-- arrival/radial.md (4). -/
theorem deficit_bound (h : Kernel G) (hr : Rigid i ν G) (hd : ∀ k, 0 ≤ deficit i ν k) :
    ∃ ρ₀ : ℝ, 1/2 < ρ₀ ∧ ρ₀ < 1 ∧ ∃ C, ∀ ρ, ρ₀ < ρ → ρ < 1 → ∀ j,
      average ρ (fun k => deficit i ν k / average ρ (scaled G) k) j ≤
        C * average ρ (excess G) j := by
  by_contra! hneg
  have pick (n : ℕ) := hneg (1 - 1/((n:ℝ)+3))
    (by have : 1/((n:ℝ)+3) ≤ 1/3 := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith)
    (sub_lt_self _ (by positivity)) n
  choose ρ hl h1 j hlt using pick
  have h0 (n : ℕ) : 1/2 ≤ ρ n := half_le (hl n)
  have hρ (n : ℕ) : 0 < ρ n := by linarith [h0 n]
  obtain ⟨C,hC⟩ := h.abs_excess
  let P (n k : ℕ) : ℝ := ρ n ^ Nat.dist k (j n)
  let A (n k : ℕ) : ℝ := average (ρ n) (scaled G) k
  have hP (n k : ℕ) : 0 ≤ P n k := pow_nonneg (hρ n).le _
  have hA (n k : ℕ) : 0 < A n k := h.average_pos (hρ n) (h1 n) k
  have hw (n k : ℕ) : 0 ≤ P n k / A n k := div_nonneg (hP n k) (hA n k).le
  have hH (n : ℕ) : 0 < average (ρ n) (excess G) (j n) := h.average_excess_pos (hρ n) (h1 n) _
  have hJ (n : ℕ) : n * average (ρ n) (excess G) (j n) < ∑' k, P n k / A n k * deficit i ν k := by
    refine (hlt n).trans_eq (tsum_congr fun k => ?_)
    rw [mul_div_assoc', div_mul_eq_mul_div]
  have hJ0 (n : ℕ) : 0 < ∑' k, P n k / A n k * deficit i ν k :=
    (mul_nonneg (Nat.cast_nonneg n) (hH n).le).trans_lt (hJ n)
  have hs (n : ℕ) : Summable fun k => P n k / A n k * deficit i ν k := by
    by_contra hn
    exact (hJ0 n).ne' (tsum_eq_zero_of_not_summable hn)
  have hi (n : ℕ) : 1 ≤ (ρ n)⁻¹ := (one_le_inv₀ (hρ n)).mpr (h1 n).le
  have hi2 (n : ℕ) : (ρ n)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (hρ n) two_pos]
    linarith [h0 n]
  have hstep (n k : ℕ) := ratio_step (hρ n) (h1 n) (hA n k) (hA n (k+1)) (hP n k) (hP n (k+1))
    (near_step (hρ n) (h1 n) k (j n)) (h.average_step (hρ n) (h1 n) k)
  have hshift (n m k : ℕ) : P n k / A n k ≤ 4^m * (P n (k+m) / A n (k+m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      refine ih.trans ?_
      rw [pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hstep n (k+m)).2.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (by nlinarith [hi n, hi2 n]) (hw n (k+m+1))
  obtain ⟨B,_,hB⟩ := h.box_average
  refine hr P A hP hA (fun n => summable_near (hρ n).le (h1 n) _) hs
    ⟨2, fun n k => ?_⟩ ⟨B, fun n k => hB _ (h0 n) (h1 n) k⟩ hJ0 (fun m => ?_) fun m => ?_
  · obtain ⟨h2,h3⟩ := h.average_step (hρ n) (h1 n) k
    have h4 := hA n k
    have h5 := hA n (k+1)
    constructor <;> dsimp only [A] at * <;> nlinarith [h0 n]
  · refine tendsto_ratio hJ0 (fun n => tsum_nonneg fun k => mul_nonneg (abs_nonneg _) (hd _))
      (6 * 4^m) fun n => ?_
    have hsm := (summable_nat_add_iff m).mpr (hs n)
    have hc0 : 0 ≤ ((ρ n)⁻¹)^2 - 1 := by nlinarith [hi n]
    have hb (k : ℕ) : |P n (k+1) / A n (k+1) - P n k / A n k| * deficit i ν (k+m) ≤
        ((((ρ n)⁻¹)^2 - 1) * 4^m) * (P n (k+m) / A n (k+m) * deficit i ν (k+m)) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hd _)
      refine (abs_ratio_step (hρ n) (h1 n) (hw n k) (hstep n k)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hshift n m k) hc0
    have h2 := ((hsm.mul_left _).of_nonneg_of_le
      (fun k => mul_nonneg (abs_nonneg _) (hd _)) hb).tsum_le_tsum hb (hsm.mul_left _)
    rw [tsum_mul_left] at h2
    have h3 : ∑' k, P n (k+m) / A n (k+m) * deficit i ν (k+m) ≤
        ∑' k, P n k / A n k * deficit i ν k := by
      rw [← (hs n).sum_add_tsum_nat_add m]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => mul_nonneg (hw n k) (hd k))
    have h4 : (n:ℝ) * (((ρ n)⁻¹)^2 - 1) ≤ 6 := by
      have := rate_le (h0 n) (h1 n) (hl n)
      nlinarith [hi n, hi2 n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr (hi n))]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    calc _ ≤ (n:ℝ) * ((((ρ n)⁻¹)^2 - 1) * 4^m *
          ∑' k, P n (k+m) / A n (k+m) * deficit i ν (k+m)) := mul_le_mul_of_nonneg_left h2 hn
      _ ≤ (n:ℝ) * ((((ρ n)⁻¹)^2 - 1) * 4^m * ∑' k, P n k / A n k * deficit i ν k) := by gcongr
      _ = ((n:ℝ) * (((ρ n)⁻¹)^2 - 1)) * (4^m * ∑' k, P n k / A n k * deficit i ν k) := by ring
      _ ≤ 6 * (4^m * ∑' k, P n k / A n k * deficit i ν k) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg (by positivity) (hJ0 n).le)
      _ = _ := by ring
  · refine tendsto_ratio hJ0 (fun n => tsum_nonneg fun k =>
      mul_nonneg (hP n k) (h.excess_pos _).le) (4^m + 2^m) fun n => ?_
    have h2 := h.excess_delay m (h0 n) (h1 n) (j n)
    calc _ ≤ (n:ℝ) * ((4^m + 2^m) * average (ρ n) (excess G) (j n)) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
      _ = (4^m + 2^m) * (n * average (ρ n) (excess G) (j n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hJ n).le (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end

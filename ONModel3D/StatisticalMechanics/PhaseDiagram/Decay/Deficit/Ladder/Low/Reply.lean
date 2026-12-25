module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Size
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Observe
import Mathlib.Tactic.Linarith

/-! The replies are at most a constant times the mean of the signal, so the changes of the
low cumulants inside the phases cost at most a constant over the root of the number of the reports.
See positive/change.md (4), slow/triangle.md, the frozen tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record Known Same sign)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem reply_size {J : Type} [Fintype J] [DecidableEq J] {A : ℝ} (hA : 1 ≤ A) : ∃ C, 0 ≤ C ∧
    ∀ {K : ℕ} {T : Walk μ K} {k : ℕ} {ξ : Record K} {f : J → Ω → ℝ}, (∀ i, Walk.Tame μ (f i)) →
      (∀ i ω, |f i ω| ≤ A) → T.mass k ξ ≠ 0 → ∀ {r : Ω → ℝ}, Walk.Tame μ r →
        |reply (T.mean k ξ) r f| ≤ C * T.mean k ξ fun ω => |r ω| := by
  let C₁ : ℝ := Fintype.card (Finset J) * A ^ Fintype.card J
  have hC₁ : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Fintype.card_pos) (one_le_pow₀ hA)
  obtain ⟨C₂,hC₂,h2⟩ := exists_removal_bound (J := J) C₁ hC₁
  refine ⟨C₂ * (2 * C₁), by positivity, fun {K T k ξ f} hf hfA hm {r} hr => ?_⟩
  have hw := T.density_integrable k ξ
  have h0 := T.density_nonneg k ξ
  have hz : 0 ≤ T.mass k ξ := integral_nonneg h0
  have h1 : ell (Walk.moments (T.mean k ξ) (fun _ => 1) f) ≤ C₁ := by
    refine (Walk.mean_abs_le hA (Walk.Tame.const 1) hf hfA hw h0 hz).trans_eq ?_
    simp only [abs_one]
    exact (congrArg (C₁ * ·) (Walk.mean_one hm)).trans (mul_one C₁)
  have h3 : ell (Walk.moments (T.mean k ξ) r f) ≤ C₁ * T.mean k ξ fun ω => |r ω| :=
    Walk.mean_abs_le hA hr hf hfA hw h0 hz
  have h4 : |T.mean k ξ r| ≤ T.mean k ξ fun ω => |r ω| := Walk.abs_ratio_le h0 hz r
  have h5 := (abs_nonneg _).trans h4
  rw [reply, slope]
  refine (abs_le_ell _ _).trans ((ell_mul_le _ _).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul (h2 _ h1).1 ?_ (ell_nonneg _) (by linarith)
  rw [sub_eq_add_neg]
  refine (ell_add_le _ _).trans ?_
  rw [ell_neg, ell_const_mul]
  have h6 := mul_le_mul h4 h1 (ell_nonneg _) h5
  linarith

namespace Stop

variable {V : Type} [Fintype V]

/-- The changes of the low cumulants inside the phases vanish for many reports. -/
theorem change_small {A : ℝ} (hA : 1 ≤ A) {l Θ : ℝ} (hl : 0 ≤ l) (hΘ : 0 ≤ Θ) : ∃ C, 0 ≤ C ∧
    ∀ {K : ℕ} {T : Walk μ K} (S : Stop T) {Q : V → Ω → ℝ} (hQ : ∀ x, Walk.Tame μ (Q x)),
      (∀ x ω, |Q x ω| ≤ A) → ∀ {ξ : Record K},
      ∑ k, upTo (S.time ξ) k (T.push k ξ) ^ 2 ≤ Θ → ∀ m N : ℕ,
        √(l / m * (N^2 * moveTwo (S.path hQ ξ))) ≤ C * N / √m ∧
        √(l / m * (N^2 * moveThree (S.path hQ ξ))) ≤ C * N / √m := by
  obtain ⟨c₁,h₁,H₁⟩ := reply_size (μ := μ) (J := Fin 1) hA
  obtain ⟨c₂,h₂,H₂⟩ := reply_size (μ := μ) (J := Fin 2) hA
  obtain ⟨c₃,h₃,H₃⟩ := reply_size (μ := μ) (J := Fin 3) hA
  let v : ℝ := Fintype.card V
  have hv : 0 ≤ v := Nat.cast_nonneg _
  let a₁ := v * (c₁^2 * Θ)
  let a₂ := v * (v * (c₂^2 * Θ))
  let a₃ := v * (v * (v * (c₃^2 * Θ)))
  have p₁ : 0 ≤ a₁ := by positivity
  have p₂ : 0 ≤ a₂ := by positivity
  have p₃ : 0 ≤ a₃ := by positivity
  let B := (8 * a₂ + 32 * a₁^2) + (20 * a₃ + 240 * (a₁ * a₂) + 1280 * a₁^3)
  have hB : 0 ≤ B := by positivity
  refine ⟨√(l * B), Real.sqrt_nonneg _, fun {K T} S {Q} hQ hQA {ξ} hs m N => ?_⟩
  have key {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (H : ∀ {k : ℕ}, T.mass k ξ ≠ 0 → ∀ {r : Ω → ℝ},
      Walk.Tame μ r → ∀ x : Fin n → V, |reply (T.mean k ξ) r fun i => Q (x i)| ≤
        c * T.mean k ξ fun ω => |r ω|) (k : Fin K) (x : Fin n → V) :
      upTo (S.time ξ) k (replyAt T Q k ξ x) ^ 2 ≤ c^2 * upTo (S.time ξ) k (T.push k ξ) ^ 2 := by
    by_cases hk : k.val < S.time ξ
    · rw [upTo_of_lt hk, upTo_of_lt hk, ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (H (S.mass_ne hk.le) (T.tame_signal k ξ) x) 2
    · rw [upTo_of_ge hk, upTo_of_ge hk]; norm_num
  have t₁ (k : Fin K) (x : V) := key h₁ (fun hm _ hr x => H₁ (fun i => hQ (x i))
    (fun i => hQA (x i)) hm hr) k ![x]
  have t₂ (k : Fin K) (x y : V) := key h₂ (fun hm _ hr x => H₂ (fun i => hQ (x i))
    (fun i => hQA (x i)) hm hr) k ![x,y]
  have t₃ (k : Fin K) (x y z : V) := key h₃ (fun hm _ hr x => H₃ (fun i => hQ (x i))
    (fun i => hQA (x i)) hm hr) k ![x,y,z]
  have total {c : ℝ} : ∑ k, c^2 * upTo (S.time ξ) k (T.push k ξ) ^ 2 ≤ c^2 * Θ := by
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs (sq_nonneg c)
  have card (a : ℝ) : ∑ _x : V, a = v * a := by
    rw [sum_const, card_univ, nsmul_eq_mul]
  have s₁ : sizeOne (S.path hQ ξ) ≤ a₁ := by
    refine (sum_le_sum fun k _ => sum_le_sum fun x _ => t₁ k x).trans ?_
    simp only [card, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (by rw [mul_sum]; exact total) hv
  have s₂ : sizeTwo (S.path hQ ξ) ≤ a₂ := by
    refine (sum_le_sum fun k _ => sum_le_sum fun x _ => sum_le_sum fun y _ => t₂ k x y).trans ?_
    simp only [card, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by rw [mul_sum]; exact total) hv) hv
  have s₃ : sizeThree (S.path hQ ξ) ≤ a₃ := by
    refine (sum_le_sum fun k _ => sum_le_sum fun x _ => sum_le_sum fun y _ =>
      sum_le_sum fun z _ => t₃ k x y z).trans ?_
    simp only [card, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by rw [mul_sum]; exact total) hv) hv) hv
  have q₁ : 0 ≤ sizeOne (S.path hQ ξ) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have q₂ : 0 ≤ sizeTwo (S.path hQ ξ) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hθ (k : Fin K) : |(S.path hQ ξ).θ k| ≤ 2 := by
    change |upTo (S.time ξ) k (T.strength k ξ)| ≤ 2
    by_cases hk : k.val < S.time ξ
    · rw [upTo_of_lt hk]; exact strength_le (S.small ξ k hk)
    · rw [upTo_of_ge hk, abs_zero]; norm_num
  have r₁ : moveTwo (S.path hQ ξ) ≤ B := by
    refine (moveTwo_le _ hθ).trans ?_
    have := pow_le_pow_left₀ q₁ s₁ 2
    have : 0 ≤ 20 * a₃ + 240 * (a₁ * a₂) + 1280 * a₁^3 := by positivity
    simp only [B]; linarith
  have r₂ : moveThree (S.path hQ ξ) ≤ B := by
    refine (moveThree_le _ hθ).trans ?_
    have := pow_le_pow_left₀ q₁ s₁ 3
    have := mul_le_mul s₁ s₂ q₂ p₁
    have : 0 ≤ 8 * a₂ + 32 * a₁^2 := by positivity
    simp only [B]; linarith
  have final {M : ℝ} (hM : M ≤ B) : √(l / m * (N^2 * M)) ≤ √(l * B) * N / √m := by
    calc √(l / m * (N^2 * M)) ≤ √(l * B * (N^2 / m)) := by
          refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM
            (sq_nonneg _)) (div_nonneg hl (Nat.cast_nonneg m))).trans_eq (by ring))
      _ = √(l * B) * N / √m := by
          rw [Real.sqrt_mul (mul_nonneg hl hB), Real.sqrt_div (sq_nonneg _),
            Real.sqrt_sq (Nat.cast_nonneg N), mul_div_assoc]
  exact ⟨final r₁, final r₂⟩

end Stop

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end

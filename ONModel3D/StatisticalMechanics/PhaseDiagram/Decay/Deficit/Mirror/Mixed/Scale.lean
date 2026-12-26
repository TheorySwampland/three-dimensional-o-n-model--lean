module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Class
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Slice

/-! Volume counting and the scale factors on one dyadic diameter class. The three powers
from the position of the anchor are canceled by the relative coarse position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed

open Finset
open MeasureTheory
open Cumulant.Count (Narrow level level_le level_far kernel one_le_scale last_scale grid
  side side_le side_pos card_grid)

variable {ι : Type} {W k : ℕ} {a : ι} {x : ι → Site} {o : Site}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β ρ : ℝ}

theorem level_sum (h : Setting β ν i j) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, ∃ C ≥ (1:ℝ), 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R →
      IsRecord (double i j ν) ρ C₀ R → ∀ W : ℕ, 1 ≤ W → W ≤ R →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι → Fintype.card ι ≤ n →
          ∀ (a : ι) (o : Site) (X : Finset (ι → Site)), (∀ x ∈ X, ∀ c, |(x a c:ℝ) - o c| ≤ W) →
            (∀ x ∈ X, Narrow W x) → ∀ k ≤ Nat.log 2 W, (∀ x ∈ X, level W x = k) →
              ∑ x ∈ X, kernel i j ν x ^ 2 ≤ 27 * (2^k)^3 *
                ((C*n)^(3006 * Fintype.card ι) *
                  (double i j ν R * (R / (W/2^k))^ρ)^(2*Fintype.card ι) *
                    (W/2^k:ℝ)^(3*Fintype.card ι)) := by
  obtain ⟨n₀,C,hC,h₀,hcl⟩ := cube_sum h hρ₀ hρ C₀
  refine ⟨n₀,C,hC,h₀,fun n hn R hR hrec W hW hwr ι _ _ hd hdn a o X hx hN k hk he => ?_⟩
  have hn₂ := h₀.trans hn
  have hl := one_le_scale hW hk
  have hlr : (W:ℝ) / 2^k ≤ R := (div_le_self (Nat.cast_nonneg _)
    (one_le_pow₀ one_le_two)).trans (Nat.cast_le.2 hwr)
  have hm : ∀ x ∈ X, anchor W k o a x ∈ grid k := fun _ hx' => anchor_mem hW hk (hx _ hx')
  have h₁ := hcl n hn R hR hrec _ hl hlr ι hd hdn a
  rw [← sum_fiberwise_of_maps_to hm]
  have hb := (Growth.profile h.state h.ne).double_pos R
  refine (sum_le_card_nsmul _ _ _ fun z _ => h₁ (fun c => o c + z c * side W k)
    _ (fun x ht l c => ?_) (fun hw x ht => ?_)).trans ?_
  · obtain ⟨hx', rfl⟩ := mem_filter.1 ht
    exact anchor_box hW hk (by rw [← he x hx']; exact level_narrow (hN x hx')) a o l c
  · exact level_wide hn₂ hk hw (he x (mem_filter.1 ht).1)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_grid k) (by positivity)

theorem power_gain {q : ℝ} {d : ℕ} (hq : 1 ≤ q) (hd : 2 ≤ d) (hρ : ρ ≤ 1.0001) :
    (q^ρ)^(2*d) * q ≤ q^(3*d) := by
  have hq₀ := zero_lt_one.trans_le hq
  rw [← Real.rpow_mul_natCast hq₀.le, ← Real.rpow_add_one hq₀.ne',
    ← Real.rpow_natCast q (3*d)]
  apply Real.rpow_le_rpow_of_exponent_le hq
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  push_cast
  nlinarith

theorem scale_gain {W R q b : ℝ} {d : ℕ} (hW : 0 < W) (hR : 0 < R) (hq : 1 ≤ q)
    (hd : 2 ≤ d) (hρ : ρ ≤ 1.0001) :
    (b * (R / (W/q))^ρ)^(2*d) * (W/q)^(3*d) ≤
      (b * (R/W)^ρ)^(2*d) * W^(3*d) * q⁻¹ := by
  have hq₀ := zero_lt_one.trans_le hq
  have h₁ : (q^ρ)^(2*d) / q^(3*d) ≤ q⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by positivity) hq₀, one_mul]
    exact power_gain hq hd hρ
  have h₂ : 0 ≤ (b * (R/W)^ρ)^(2*d) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  rw [show R / (W/q) = R/W * q by field_simp, Real.mul_rpow (by positivity) (by positivity),
    ← mul_assoc, mul_pow _ (q^ρ), div_pow]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h₁ (by positivity))

theorem volume_cancel {W q : ℝ} (hW : 0 < W) (hq : 0 < q) :
    (2 * (W/q)/W)^3 * (27 * q^3) = 216 := by field_simp; norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed
end

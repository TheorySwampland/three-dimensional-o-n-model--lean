module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure.Fixed
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Small
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Result

/-! The fixed-field estimate in all sufficiently large volumes, with the
small-field initialization from zero spontaneous magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure

open Set Filter PhaseDiagram Moderate
open Moderate.Pressure (exists_small_field elementary mem_outer fieldConstant fieldConstant_nonneg)

variable {N : ℕ+} {β : ℝ} {a b c : Fin N}

/-- The excess stays of order `u ^ 4` through an anisotropy of order `u ^ (Q - 4)`,
at a field of cost at most `u ^ Q`. -/
theorem exists_scale (hN : 2 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    ∃ C c₀ u₁ : ℝ, 0 < C ∧ 0 < c₀ ∧ 0 < u₁ ∧ u₁ ≤ 1 ∧ ∀ u : ℝ, 0 < u → u ≤ u₁ → ∀ᶠ k in atTop,
      ∃ h, 0 < h ∧ h * level β a b k 0 h ≤ u ^ Q ∧
        ∀ s ∈ Icc 0 (c₀ * u ^ (Q - 4)), excess β a b c k s h ≤ C * u ^ 4 := by
  have hA := Anisotropy.anisotropyBound hβ hab hca hcb
  obtain ⟨K, u₀, hK, h0, hu₁, hV⟩ := variance hβ hab hca hcb
    (Sweep.sweepBound hβ hab hca hcb) (Record.predictionBound hβ hab) (Record.tailBound hβ hab) hA
  obtain ⟨A, hA0, hA⟩ := hA
  obtain ⟨L, hL, hS⟩ := exists_small_field hN hβ hz hab hca hcb
  have E := elementary hβ.le hab hca hcb
  have hc := mem_outer.mpr ⟨hca, hcb⟩
  let n : ℝ := (N : ℕ) ^ 2
  have hn : 0 ≤ n := by positivity
  let C := fieldConstant n K + (4 * A + 3)
  have hF := fieldConstant_nonneg (n := n) (K := K) hn
  have hC : 0 < C := by positivity
  let K' := 4 * K + 2
  let B := 4 * n * (2 + K' * ((C + 1) * Real.exp (n * K') + 1))
  have hB : 0 ≤ B := by positivity
  let c₀ := 1 / (2 + B)
  have hc₀ : 0 < c₀ := by positivity
  have hc1 : (2 + B) * c₀ = 1 := mul_one_div_cancel (by positivity)
  have hc2 : 2 * c₀ ≤ 1 := by linarith [mul_nonneg hB hc₀.le]
  have hc3 : B * c₀ ≤ 1 := by linarith
  refine ⟨(C + 1) * Real.exp (n * K'), c₀, u₀ ^ 2, by positivity, hc₀, by positivity,
    pow_le_one₀ h0.le hu₁, fun u hu hu₀ => ?_⟩
  have hu1 : u ≤ 1 := hu₀.trans (pow_le_one₀ h0.le hu₁)
  let h₀ := min (u ^ Q / 2) ((u ^ 2 / L) ^ 125)
  have hh₀ : 0 < h₀ := lt_min (by positivity) (by positivity)
  have hh1 : h₀ ≤ u ^ Q / 2 := min_le_left _ _
  have huQ : u ^ Q ≤ 1 := Real.rpow_le_one hu.le hu1 (by norm_num [Q])
  have hpQ := Real.rpow_pos_of_pos hu Q
  have hh2 : L * h₀ ^ (1/125 : ℝ) ≤ u ^ 2 := by
    calc
      _ ≤ L * (((u ^ 2 / L) ^ 125) ^ (1/125 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh₀.le (min_le_right _ _) (by norm_num)) hL.le
      _ = L * (u ^ 2 / L) := by
        rw [← Real.rpow_natCast _ 125, ← Real.rpow_mul (by positivity)]
        norm_num
      _ = _ := mul_div_cancel₀ _ hL.ne'
  let l := Real.log (1 / (scale u * h₀))
  have hl : 0 ≤ l := by
    refine Real.log_nonneg ((le_div_iff₀ (mul_pos (scale_pos hu) hh₀)).mpr ?_)
    rw [one_mul]
    exact (mul_le_of_le_one_left hh₀.le (scale_le hu hu1)).trans (by linarith)
  let ε := (u ^ 4 / (n * l + 1)) ^ 2
  have hε : 0 < ε := by positivity
  have hroot : √ε = u ^ 4 / (n * l + 1) := Real.sqrt_sq (by positivity)
  have hnl : 0 ≤ n * l := by positivity
  have hε8 : ε ≤ u ^ 8 := by
    calc
      ε ≤ (u ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity)
        (div_le_self (by positivity) (by linarith)) 2
      _ = _ := by ring
  have hεu : n * √ε * l ≤ u ^ 4 := by
    rw [hroot]
    calc
      _ = u ^ 4 * (n * l / (n * l + 1)) := by ring
      _ ≤ u ^ 4 := mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).mpr (by linarith))
  filter_upwards [hV h₀ ε hh₀ hε, hA h₀ (u ^ 4) hh₀ (by positivity),
    hS h₀ hh₀ (by linarith)] with k h1 h2 h3
  refine exists_field E hab hc hK.le h1 h0 hu₁ hu hu₀ hε.le hε8 hh₀ (by linarith)
    (h3.trans hh2) hεu (by simp only [C]; linarith) hc2 hc3 fun s hs hm => ?_
  have hs4 : s ≤ u ^ (Q - 4) :=
    hs.2.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  have hhu : h₀ ≤ u ^ (Q - 2) := (by linarith : h₀ ≤ u ^ Q).trans
    (Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith))
  have h4 := h2 (u ^ (Q - 2)) ⟨hhu, Real.rpow_le_one hu.le hu1 (by norm_num [Q])⟩ s
    ⟨hs.1, hs4.trans (Real.rpow_le_one hu.le hu1 (by norm_num [Q]))⟩
  have h5 := E.excess_le (k := k) hs.1 (Real.rpow_pos_of_pos hu (Q - 2))
  have h6 : level β a b k s (u ^ (Q - 2)) ^ 2 ≤ u ^ 4 := by
    calc
      _ ≤ (u ^ 2) ^ 2 := pow_le_pow_left₀ (E.level_nonneg hs.1 (by positivity)) hm 2
      _ = _ := by ring
  have h7 : s ^ (1/3 : ℝ) ≤ u ^ 4 := by
    calc
      _ ≤ (u ^ (Q - 4)) ^ (1/3 : ℝ) := Real.rpow_le_rpow hs.1 hs4 (by norm_num)
      _ ≤ _ := by
        rw [← Real.rpow_mul hu.le, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num [Q])
  have h8 : (u ^ (Q - 2)) ^ 2 ≤ u ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num [Q])
  have h9 : A * (s ^ (1/3 : ℝ) + (u ^ (Q - 2)) ^ 2) ≤ A * (u ^ 4 + u ^ 4) := by gcongr
  have h10 : 0 ≤ fieldConstant n K * u ^ 4 := by positivity
  simp only [C]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Falling
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Normalized falling factorials converge to the corresponding powers
at any convergent sequence of grid points. The basis factors stay in
the unit interval on the entire grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Filter
open scoped Topology

theorem choose_subgrid {m n j k : ℕ} (hj : j ≤ n) (hk : k ≤ m) :
    m.choose k ≤ (n+m).choose (j+k) := by
  have h := Nat.choose_le_choose (n-j+m-k) (show n-j+m ≤ n+m by omega)
  rw [Nat.choose_symm (by omega : k ≤ n-j+m),show n-j+m-k = n+m-(j+k) by omega,
    Nat.choose_symm (by omega : j+k ≤ n+m)] at h
  exact (Nat.choose_le_choose k (show m ≤ n-j+m by omega)).trans h

theorem fallingBasis_unit {m n j l : ℕ} (hj : j ≤ n) (hl : l ≤ n+m) :
    fallingBasis n j (n+m) l ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : l < j ∨ j+m < l
  · simp [fallingBasis_outside hl h]
  obtain ⟨k,hk,rfl⟩ : ∃ k, k ≤ m ∧ l = j+k := ⟨l-j,by omega,by omega⟩
  have hp : 0 < ((n+m).choose (j+k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [fallingBasis_add hj hk]
  exact ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast choose_subgrid hj hk)⟩

theorem tendsto_falling_power {p : ℕ → ℕ} {x : ℝ}
    (ht : Tendsto (fun N => (p N : ℝ) / N) atTop (𝓝 x)) (j : ℕ) :
    Tendsto (fun N : ℕ => ((p N).descFactorial j : ℝ) / (N : ℝ)^j) atTop (𝓝 (x^j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hz := (tendsto_const_nhds (x := (j : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hs : Tendsto (fun N => ((p N - j : ℕ) : ℝ) / N) atTop (𝓝 x) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ht.sub hz) ht
      · intro N
        dsimp only
        rw [← sub_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [sub_le_iff_le_add]
        exact_mod_cast (show p N ≤ p N - j + j by omega)
      · intro N
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le (p N) j
    rw [pow_succ']
    simpa only [Nat.descFactorial_succ,Nat.cast_mul,pow_succ',div_mul_div_comm] using hs.mul ih

theorem tendsto_self_ratio :
    Tendsto (fun N : ℕ => (N : ℝ) / N) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (div_self (by positivity : (N : ℝ) ≠ 0)).symm

theorem tendsto_fallingBasis {p : ℕ → ℕ} {x : ℝ}
    (ht : Tendsto (fun N => (p N : ℝ) / N) atTop (𝓝 x)) (hp : ∀ N, p N ≤ N)
    {n j : ℕ} (hj : j ≤ n) :
    Tendsto (fun N => fallingBasis n j N (p N)) atTop (𝓝 (x^j * (1-x)^(n-j))) := by
  have hsub : Tendsto (fun N => ((N - p N : ℕ) : ℝ) / N) atTop (𝓝 (1-x)) := by
    simpa only [Nat.cast_sub (hp _),sub_div] using tendsto_self_ratio.sub ht
  have hnum := (tendsto_falling_power ht j).mul (tendsto_falling_power hsub (n-j))
  have hden := tendsto_falling_power (p := id) tendsto_self_ratio n
  have ht' := hnum.div hden (by simp)
  rw [one_pow,div_one] at ht'
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Pi.div_apply,id_eq,div_mul_div_comm,← pow_add,Nat.add_sub_of_le hj,fallingBasis]
  exact div_div_div_cancel_right₀ (by positivity : (N : ℝ)^n ≠ 0) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure.Growth
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Fixed

/-! The field choice and uniform bound on the excess for one torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure

open Set Moderate
open Moderate.Pressure (fieldConstant fieldConstant_nonneg Elementary outer level_continuous
  level_mono level_le_one level_deriv_plane excess_deriv_field excess_deriv_plane
  spread_nonneg excess_slope_plane)
open Moderate.Variance (gauge)

variable {N : ℕ+} {β : ℝ} {a b c : Fin N} {k : ℕ}

/-- When the field cost stays above half its initial value, the variance
estimate applies at the instantaneous scale. -/
theorem spread_bound {K S D m u₀ u h s ε c₀ : ℝ} (hK : 0 ≤ K)
    (h0 : 0 < u₀) (hu₁ : u₀ ≤ 1) (hu : 0 < u) (hu₀ : u ≤ u₀ ^ 2) (hε : ε ≤ u ^ 8)
    (hh : 0 < h) (hhu : h ≤ u ^ (Q - 2)) (hc₀ : 2 * c₀ ≤ 1) (hs : s ≤ c₀ * u ^ (Q - 4))
    (hm : m ≤ 1) (hD : m ^ 4 ≤ D) (h1 : u ^ 2 ≤ 2 * m) (h2 : u ^ Q ≤ 2 * (h * m))
    (hS : ∀ v : ℝ, 0 < v → v ≤ u₀ → v ^ Q = h * m → s ≤ v ^ (Q - 4) →
      v ^ 2 ≤ 4 * m → h * m * S ≤ K * gauge v m + ε) :
    u ^ (Q - 4) * S ≤ (4 * K + 2) * (u ^ 4 + D) := by
  have hQ : 0 < Q := by norm_num [Q]
  have hm0 : 0 < m := by linarith [pow_pos hu 2]
  let v := (h * m) ^ Q⁻¹
  have hv : 0 < v := by positivity
  have hvm : v ^ Q = h * m := Real.rpow_inv_rpow (by positivity) hQ.ne'
  have huv : u ^ Q ≤ 2 * v ^ Q := hvm.symm ▸ h2
  have hv0 : v ≤ u₀ := by
    refine (Real.rpow_le_rpow_iff hv.le h0.le hQ).mp ?_
    calc
      v ^ Q ≤ h := hvm.trans_le (mul_le_of_le_one_right hh.le hm)
      _ ≤ (u₀ ^ 2) ^ (Q - 2) :=
        hhu.trans (Real.rpow_le_rpow hu.le hu₀ (by norm_num [Q]))
      _ ≤ u₀ ^ Q := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
        exact Real.rpow_le_rpow_of_exponent_ge h0 hu₁ (by norm_num [Q])
  have h3 : v ^ 2 ≤ 4 * m := by
    rcases le_total v u with h | h
    · exact (pow_le_pow_left₀ hv.le h 2).trans (by linarith)
    have h4 : v ^ (Q - 2) * v ^ 2 = v ^ Q := by simpa using split_power hv 2
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hv (Q - 2))
    rw [h4, hvm]
    exact mul_le_mul (hhu.trans (Real.rpow_le_rpow hu.le h (by norm_num [Q])))
      (by linarith) hm0.le (by positivity)
  have h4 : s ≤ v ^ (Q - 4) := by
    have h5 : u ^ (Q - 4) ≤ 2 * v ^ (Q - 4) := by
      simpa using power_compare hu hv huv 4 (by norm_num [Q])
    linarith only [hs, h5, mul_le_mul_of_nonneg_right hc₀ (Real.rpow_pos_of_pos hu (Q - 4)).le]
  refine spread_scale hK hu hv hD huv hε ?_
  rw [hvm]
  exact hS v hv hv0 hvm h4 h3

/-- A field of cost at most `u ^ Q` at which the excess stays of order `u ^ 4`. -/
theorem exists_field (E : Elementary β a b c) (hab : a ≠ b) (hc : c ∈ outer a b)
    {K C u₀ h₀ u ε c₀ : ℝ} (hK : 0 ≤ K) (hS : Spread β a b c k K u₀ h₀ ε) (h0 : 0 < u₀)
    (hu₁ : u₀ ≤ 1) (hu : 0 < u) (hu₀ : u ≤ u₀ ^ 2) (hε0 : 0 ≤ ε) (hε : ε ≤ u ^ 8)
    (hh₀ : 0 < h₀) (hhu : h₀ ≤ u ^ Q) (hst : level β a b k 0 h₀ ≤ u ^ 2)
    (hεu : (N : ℕ) ^ 2 * √ε * Real.log (1 / (scale u * h₀)) ≤ u ^ 4)
    (hC : fieldConstant ((N : ℕ) ^ 2) K ≤ C) (hc₀ : 2 * c₀ ≤ 1)
    (hcn : 4 * (N : ℕ) ^ 2 * (2 + (4 * K + 2) * ((C + 1) *
      Real.exp ((N : ℕ) ^ 2 * (4 * K + 2)) + 1)) * c₀ ≤ 1)
    (hA : ∀ s ∈ Icc 0 (c₀ * u ^ (Q - 4)), level β a b k s (u ^ (Q - 2)) ≤ u ^ 2 →
      excess β a b c k s (u ^ (Q - 2)) ≤ C * u ^ 4) :
    ∃ h, 0 < h ∧ h * level β a b k 0 h ≤ u ^ Q ∧ ∀ s ∈ Icc 0 (c₀ * u ^ (Q - 4)),
      excess β a b c k s h ≤ (C + 1) * Real.exp ((N : ℕ) ^ 2 * (4 * K + 2)) * u ^ 4 := by
  have hu1 : u ≤ 1 := hu₀.trans (pow_le_one₀ h0.le hu₁)
  have hC0 : 0 ≤ C := (fieldConstant_nonneg (by positivity)).trans hC
  have h2 : 0 < u ^ (Q - 2) := by positivity
  have h21 : u ^ (Q - 2) ≤ 1 := Real.rpow_le_one hu.le hu1 (by norm_num [Q])
  have hle : u ^ Q ≤ u ^ (Q - 2) := Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith)
  have hc1 : c₀ ≤ 1 := by linarith
  have key (h : ℝ) (hh : h₀ ≤ h) (hhu' : h ≤ u ^ (Q - 2))
      (hd : h * level β a b k 0 h = u ^ Q ∧ excess β a b c k 0 h ≤ C * u ^ 4 ∨
        h = u ^ (Q - 2) ∧ level β a b k 0 h ≤ u ^ 2 ∧ ∀ s ∈ Icc 0 (c₀ * u ^ (Q - 4)),
          level β a b k s h ≤ u ^ 2 → excess β a b c k s h ≤ C * u ^ 4) :
      ∀ s ∈ Icc 0 (c₀ * u ^ (Q - 4)), excess β a b c k s h ≤
        (C + 1) * Real.exp ((N : ℕ) ^ 2 * (4 * K + 2)) * u ^ 4 := by
    have hh0 : 0 < h := hh₀.trans_le hh
    refine excess_plane (m := fun s => level β a b k s h) (D := fun s => excess β a b c k s h)
      (S := fun s => spread β a b c k s h) (by positivity) (by positivity) hu hC0 hh0 hhu' hc1 hcn
      (fun s => level_deriv_plane s h) (fun s => excess_deriv_plane hab hc s h)
      (fun _ => spread_nonneg c) (fun _ _ => excess_slope_plane hab hc)
      (fun _ hs => E.level_slope_plane hs.1 hh0 hab hc) ?_ hd
    intro s hs hm hm'
    have hs1 : s ≤ 1 := hs.2.trans ((mul_le_of_le_one_left (by positivity) hc1).trans
      (Real.rpow_le_one hu.le hu1 (by norm_num [Q])))
    exact spread_bound hK h0 hu₁ hu hu₀ hε hh0 hhu' hc₀ hs.2 level_le_one
      (E.level_pow_le hs.1 hh0) hm hm' (hS h ⟨hh, hhu'.trans h21⟩ s ⟨hs.1, hs1⟩)
  have heq : u ^ (Q - 2) * u ^ 2 = u ^ Q := by simpa using split_power hu 2
  by_cases hm : level β a b k 0 (u ^ (Q - 2)) ≤ u ^ 2
  · exact ⟨_, h2, (mul_le_mul_of_nonneg_left hm h2.le).trans_eq heq,
      key _ (hhu.trans hle) le_rfl (.inr ⟨rfl, hm, hA⟩)⟩
  have hcont : ContinuousOn (fun h => h * level β a b k 0 h) (Icc 0 (u ^ (Q - 2))) :=
    (continuous_id.mul (level_continuous 0)).continuousOn
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc h2.le hcont (show u ^ Q ∈ _ from
    ⟨by rw [zero_mul]; positivity, heq.symm.trans_le (mul_le_mul_of_nonneg_left (not_le.mp hm).le h2.le)⟩)
  simp only at he
  have hh2 : u ^ Q ≤ h := he ▸ mul_le_of_le_one_right hh.1 level_le_one
  have hh1 : h₀ ≤ h := hhu.trans hh2
  refine ⟨h, hh₀.trans_le hh1, he.le, key h hh1 hh.2 (.inl ⟨he, ?_⟩)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ u ^ 4))
  exact excess_field (M := fun t => level β a b k 0 t) (A := fun t => excess β a b c k 0 t)
    (S := fun t => spread β a b c k 0 t) (by positivity) hK hε0 hh₀ hh1 (hh.2.trans h21) hu hu1
    (level_continuous 0) (level_mono 0) (fun t ht => E.level_nonneg le_rfl (hh₀.trans_le ht.1))
    (fun t => excess_deriv_field hab hc 0 t)
    (fun t ht => E.excess_slope_field le_rfl (hh₀.trans_le ht.1) hc)
    (fun t ht => E.level_pow_le le_rfl (hh₀.trans_le ht.1))
    (fun t ht => E.excess_le_sq (hh₀.trans_le ht.1) hab hc)
    (fun t ht v hv hvu hvt hvm =>
      hS t ⟨ht.1, ht.2.trans (hh.2.trans h21)⟩ 0 ⟨le_rfl, zero_le_one⟩ v hv
        (hvu.trans (hu₀.trans (pow_le_of_le_one h0.le hu₁ (by norm_num)))) hvt (by positivity) hvm)
    he.symm hst hεu

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure
end

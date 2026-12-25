module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Plane
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Scale

/-! The excess at a fixed field in one finite volume, moderate.md, section 6, items 2
and 3. The variance estimate enters at the fields above a positive one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure

open Set

variable {N : ℕ+} {β : ℝ} {a b c : Fin N} {k : ℕ}

/-- The variance estimate in one volume. -/
def Spread (β : ℝ) (a b c : Fin N) (k : ℕ) (K u₀ h₀ ε : ℝ) : Prop :=
  ∀ h ∈ Icc h₀ 1, ∀ s ∈ Icc (0:ℝ) 1, ∀ u : ℝ, 0 < u → u ≤ u₀ →
    u ^ 23 = h * level β a b k s h → s ≤ u ^ 19 → u ^ 2 ≤ 4 * level β a b k s h →
      h * level β a b k s h * spread β a b c k s h ≤
        K * (u ^ 8 * (1 + (level β a b k s h / u) ^ 2)) + ε

/-- The constant at zero anisotropy. -/
def fieldConstant (n K : ℝ) : ℝ := (2 + 8 * n * √K) * (1 + 2 * (2 + 8 * n * √K))

theorem fieldConstant_nonneg {n K : ℝ} (hn : 0 ≤ n) : 0 ≤ fieldConstant n K := by
  unfold fieldConstant
  positivity

theorem excess_zero (E : Elementary β a b c) (hab : a ≠ b) (hc : c ∈ outer a b)
    {K u₀ h₀ h u ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (hS : Spread β a b c k K u₀ h₀ ε)
    (hh₀ : 0 < h₀) (hh : h₀ ≤ h) (hh1 : h ≤ 1) (hu : 0 < u) (hu₀ : u ≤ u₀)
    (hhu : u ^ 23 = h * level β a b k 0 h) (hst : level β a b k 0 h₀ ≤ u ^ 2)
    (hεu : (N : ℕ) ^ 2 * √ε * Real.log (1 / h₀) ≤ u ^ 4) :
    excess β a b c k 0 h ≤ fieldConstant ((N : ℕ) ^ 2) K * u ^ 4 :=
  excess_field (M := fun t => level β a b k 0 t) (A := fun t => excess β a b c k 0 t)
    (S := fun t => spread β a b c k 0 t) (by positivity) hK hε hh₀ hh hh1 hu hu₀
    (level_continuous 0) (level_mono 0) (fun t ht => E.level_nonneg le_rfl (hh₀.trans_le ht.1))
    (fun t => excess_deriv_field hab hc 0 t)
    (fun t ht => E.excess_slope_field le_rfl (hh₀.trans_le ht.1) hc)
    (fun t ht => E.level_pow_le le_rfl (hh₀.trans_le ht.1))
    (fun t ht => E.excess_le_sq (hh₀.trans_le ht.1) hab hc)
    (fun t ht v hv hvu hvt hvm => hS t ⟨ht.1, ht.2.trans hh1⟩ 0 ⟨le_rfl, zero_le_one⟩ v hv hvu hvt
      (by positivity) hvm) hhu hst hεu

/-- The spread is bounded by the excess where the level is not small. -/
theorem spread_bound (E : Elementary β a b c) {K u₀ h₀ h s u ε c₀ : ℝ} (hK : 0 ≤ K)
    (hS : Spread β a b c k K u₀ h₀ ε) (h0 : 0 < u₀) (hu₁ : u₀ ≤ 1) (hu : 0 < u) (hu₀ : u ≤ u₀ ^ 2)
    (hε : ε ≤ u ^ 8) (hh₀ : 0 < h₀) (hh : h₀ ≤ h) (hhu : h ≤ u ^ 21) (hc₀ : 2 ^ 19 * c₀ ≤ 1)
    (hs : s ∈ Icc 0 (c₀ * u ^ 19)) (h1 : u ^ 2 ≤ 2 * level β a b k s h)
    (h2 : u ^ 23 ≤ 2 * (h * level β a b k s h)) :
    u ^ 19 * spread β a b c k s h ≤ (2 ^ 20 * K + 2 ^ 23) * (u ^ 4 + excess β a b c k s h) := by
  have hh0 : 0 < h := hh₀.trans_le hh
  have hu1 : u ≤ 1 := hu₀.trans (pow_le_one₀ h0.le hu₁)
  have hm : 0 < h * level β a b k s h := by linarith [pow_pos hu 23]
  let v := (h * level β a b k s h) ^ (1/23 : ℝ)
  have hv : 0 < v := Real.rpow_pos_of_pos hm _
  have hvm : v ^ 23 = h * level β a b k s h := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    norm_num
  obtain ⟨h3, h4, h5⟩ := scale_range hu hu₀ hu₁ h0 hv hh0.le hhu level_le_one hvm h1 h2
  have h6 : s ≤ v ^ 19 := by
    have h7 : u ^ 19 ≤ 2 ^ 19 * v ^ 19 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hu.le h4 19
    have h8 : 0 ≤ u ^ 19 := by positivity
    have h9 : 2 ^ 19 * s ≤ 2 ^ 19 * v ^ 19 := by
      calc
        2 ^ 19 * s ≤ 2 ^ 19 * (c₀ * u ^ 19) := by gcongr; exact hs.2
        _ = 2 ^ 19 * c₀ * u ^ 19 := by ring
        _ ≤ 1 * u ^ 19 := by gcongr
        _ ≤ _ := by rwa [one_mul]
    exact le_of_mul_le_mul_left h9 (by positivity)
  have hv1 : v ^ 19 ≤ 1 := pow_le_one₀ hv.le (h3.trans hu₁)
  exact spread_le hK hu hv (E.level_pow_le hs.1 hh0) h4 hvm hε
    (hS h ⟨hh, hhu.trans (pow_le_one₀ hu.le hu1)⟩ s ⟨hs.1, h6.trans hv1⟩ v hv h3 hvm h6 h5)

/-- A field whose cost is `u ^ 23` keeps the excess of the order `u ^ 4`. -/
theorem exists_field (E : Elementary β a b c) (hab : a ≠ b) (hc : c ∈ outer a b)
    {K C u₀ h₀ u ε c₀ : ℝ} (hK : 0 ≤ K) (hS : Spread β a b c k K u₀ h₀ ε) (h0 : 0 < u₀)
    (hu₁ : u₀ ≤ 1) (hu : 0 < u) (hu₀ : u ≤ u₀ ^ 2) (hε0 : 0 ≤ ε) (hε : ε ≤ u ^ 8) (hh₀ : 0 < h₀)
    (hhu : h₀ ≤ u ^ 23) (hst : level β a b k 0 h₀ ≤ u ^ 2)
    (hεu : (N : ℕ) ^ 2 * √ε * Real.log (1 / h₀) ≤ u ^ 4)
    (hC : fieldConstant ((N : ℕ) ^ 2) K ≤ C) (hc₀ : 2 ^ 19 * c₀ ≤ 1)
    (hcn : 4 * (N : ℕ) ^ 2 * (2 + (2 ^ 20 * K + 2 ^ 23) * ((C + 1) *
      Real.exp ((N : ℕ) ^ 2 * (2 ^ 20 * K + 2 ^ 23)) + 1)) * c₀ ≤ 1)
    (hA : ∀ s ∈ Icc 0 (c₀ * u ^ 19), level β a b k s (u ^ 21) ≤ u ^ 2 →
      excess β a b c k s (u ^ 21) ≤ C * u ^ 4) :
    ∃ h, 0 < h ∧ h * level β a b k 0 h ≤ u ^ 23 ∧ ∀ s ∈ Icc 0 (c₀ * u ^ 19),
      excess β a b c k s h ≤
        (C + 1) * Real.exp ((N : ℕ) ^ 2 * (2 ^ 20 * K + 2 ^ 23)) * u ^ 4 := by
  have hu1 : u ≤ 1 := hu₀.trans (pow_le_one₀ h0.le hu₁)
  have hC0 : 0 ≤ C := (fieldConstant_nonneg (by positivity)).trans hC
  have h21 : 0 < u ^ 21 := by positivity
  have hle : u ^ 23 ≤ u ^ 21 := pow_le_pow_of_le_one hu.le hu1 (by norm_num)
  have hc1 : c₀ ≤ 1 := by linarith
  have key (h : ℝ) (hh : h₀ ≤ h) (hhu' : h ≤ u ^ 21)
      (hd : h * level β a b k 0 h = u ^ 23 ∧ excess β a b c k 0 h ≤ C * u ^ 4 ∨
        h = u ^ 21 ∧ level β a b k 0 h ≤ u ^ 2 ∧ ∀ s ∈ Icc 0 (c₀ * u ^ 19),
          level β a b k s h ≤ u ^ 2 → excess β a b c k s h ≤ C * u ^ 4) :
      ∀ s ∈ Icc 0 (c₀ * u ^ 19), excess β a b c k s h ≤
        (C + 1) * Real.exp ((N : ℕ) ^ 2 * (2 ^ 20 * K + 2 ^ 23)) * u ^ 4 := by
    have hh0 : 0 < h := hh₀.trans_le hh
    exact excess_plane (m := fun s => level β a b k s h) (D := fun s => excess β a b c k s h)
      (S := fun s => spread β a b c k s h) (by positivity) (by positivity) hu hC0 hh0 hhu' hc1 hcn
      (fun s => level_deriv_plane s h) (fun s => excess_deriv_plane hab hc s h)
      (fun _ => spread_nonneg c) (fun _ _ => excess_slope_plane hab hc)
      (fun _ hs => E.level_slope_plane hs.1 hh0 hab hc)
      (fun _ hs => spread_bound E hK hS h0 hu₁ hu hu₀ hε hh₀ hh hhu' hc₀ hs) hd
  by_cases hm : level β a b k 0 (u ^ 21) ≤ u ^ 2
  · refine ⟨u ^ 21, h21, ?_, key _ (hhu.trans hle) le_rfl (.inr ⟨rfl, hm, hA⟩)⟩
    calc
      _ ≤ u ^ 21 * u ^ 2 := by gcongr
      _ = _ := by ring
  · have hcont : ContinuousOn (fun h => h * level β a b k 0 h) (Icc 0 (u ^ 21)) :=
      (continuous_id.mul (level_continuous 0)).continuousOn
    obtain ⟨h, hh, he⟩ := intermediate_value_Icc h21.le hcont (show u ^ 23 ∈ _ from by
      refine ⟨by rw [zero_mul]; positivity, ?_⟩
      calc
        u ^ 23 = u ^ 21 * u ^ 2 := by ring
        _ ≤ _ := by gcongr; exact (not_le.mp hm).le)
    simp only at he
    have hh2 : u ^ 23 ≤ h := he ▸ mul_le_of_le_one_right hh.1 level_le_one
    have hh1 : h₀ ≤ h := hhu.trans hh2
    refine ⟨h, hh₀.trans_le hh1, he.le, key h hh1 hh.2 (.inl ⟨he, ?_⟩)⟩
    exact (excess_zero E hab hc hK hε0 hS hh₀ hh1 (hh.2.trans (pow_le_one₀ hu.le hu1)) hu
      (hu₀.trans (pow_le_of_le_one h0.le hu₁ (by norm_num))) he.symm hst hεu).trans
        (by gcongr)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure
end

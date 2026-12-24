module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Iterate
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Graph

/-! The gain of the third colour, uniform-phase-diagram/ordering/spectator.md, (4)–(7), in a
nonnegative field along the first axis, ordering/deficit.md, (5). The logarithm of
the rotated integral carries, besides the curvature of its own plane, a share of the
curvature of the plane perpendicular to the field. The share is inverse to the double
logarithm of the size of the support. The price is a factor two on the couplings of
the edges where the table is not a gradient -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane
open LayerBridge.Capacity (exchange)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {α : E → ℝ}

/-- The gain with a free rate and a free number of doublings. The angle is `r`, the
table `α` is supported on `S` and is the gradient of `φ` off `D`. -/
theorem spectator_gain (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {S D : Finset E} {φ : I → ℝ} (h0 : ∀ e, e ∉ S → α e = 0)
    (h1 : ∀ e, |α e| ≤ 1) (hφ : ∀ e, e ∉ D → α e = φ (v e) - φ (u e))
    {K V : ℝ} (hK : 0 ≤ K) (hJK : ∀ e ∈ S, J e ≤ K) (hV : 1 ≤ V) (hS : (S.card : ℝ) ≤ V)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/32) (r : ℝ) (j : ℕ) :
    (1 - loss δ) ^ (2 * j) * (r ^ 2 / 2 * stiff (N := N) a b c u v J h δ α) -
      r ^ 4 / 4 ^ j * (96 * δ ^ 3 * V ^ 4 * Real.exp (2 * K) +
        stiff (N := N) a b c u v J h δ α ^ 2 / 8) ≤
      Real.log (spun a b u v (doubled D J) (energy (N := N) a u v (doubled D J) h 0)
        (fun e => r * α e) / partition (energy (N := N) a u v J h 0)) := by
  classical
  have hz : 0 < total (N := N) a u v J h := total_pos
  refine (log_relative_lower (N := N) (u := u) (v := v) hab hac hbc hJ hh h0 h1 hK hJK hV hS hδ hδ1
    r j).trans (Real.log_le_log
      (zero_lt_one.trans_le (one_le_relative hab hac hbc hJ hh hδ r)) ?_)
  refine div_le_div_of_nonneg_right ?_ hz.le
  have hb := bright_le (N := N) (u := u) (v := v) (α := fun e => r * α e) (φ := fun i => r * φ i)
    (S := D) hab hac hbc hJ hh hδ fun e he => by rw [hφ e he]; ring
  have hp : 0 < spun a b u v (doubled D J) (energy (N := N) a u v (doubled D J) h 0)
      fun e => r * α e := by
    refine ENNReal.ofReal_pos.mp (lt_of_lt_of_le ?_ (((base_eq hab hac hbc hJ hh).symm.trans_le
      (base_le_bright hJ hh hδ _)).trans hb))
    exact ENNReal.ofReal_pos.mpr hz
  exact ENNReal.toReal_le_of_le_ofReal hp.le hb

/-- The rate of the third colour for a support of size `V`. -/
def rate (V : ℝ) : ℝ := 1 / (96 * Real.log (2 + Real.log V))

/-- The logarithmic scale of a support. -/
theorem scale_bounds {V : ℝ} (hV : 1 ≤ V) : 1/2 < Real.log (2 + Real.log V) ∧
    2 ≤ 2 + Real.log V ∧ 2 + Real.log V ≤ 2 * V := by
  have h1 := Real.log_nonneg hV
  have h2 := Real.log_le_sub_one_of_pos (show 0 < V by linarith)
  have h3 : Real.log 2 ≤ Real.log (2 + Real.log V) := Real.log_le_log (by norm_num) (by linarith)
  have h4 := Real.log_two_gt_d9
  exact ⟨by linarith,by linarith,by linarith⟩

theorem rate_bounds {V : ℝ} (hV : 1 ≤ V) : 0 < rate V ∧ rate V ≤ 1/32 := by
  have h1 := (scale_bounds hV).1
  refine ⟨by rw [rate]; positivity,?_⟩
  rw [rate]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem loss_rate {V : ℝ} (hV : 1 ≤ V) : loss (rate V) = ((2 + Real.log V) ^ 3)⁻¹ := by
  obtain ⟨h1,h2,-⟩ := scale_bounds hV
  have hL : 0 < 2 + Real.log V := by linarith
  have hl : Real.log (2 + Real.log V) ≠ 0 := by linarith
  have he : -(1 / (32 * rate V)) = -(3 * Real.log (2 + Real.log V)) := by
    rw [rate]
    field_simp
    norm_num
  rw [loss, he, Real.exp_neg, show (3:ℝ) = ((3:ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
    Real.exp_log hL]

/-- The gain of the third colour with the double logarithmic rate. -/
theorem spectator_gain_log (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {S D : Finset E} {φ : I → ℝ} (h0 : ∀ e, e ∉ S → α e = 0)
    (h1 : ∀ e, |α e| ≤ 1) (hφ : ∀ e, e ∉ D → α e = φ (v e) - φ (u e))
    {K V : ℝ} (hK : 0 ≤ K) (hJK : ∀ e ∈ S, J e ≤ K) (hV : 1 ≤ V) (hS : (S.card : ℝ) ≤ V)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ 2 / 2 * (curvature u v J a b (energy (N := N) a u v J h 0) α +
        rate V * curvature u v J b c (energy (N := N) a u v J h 0) α) -
      6 * Real.exp (2 * K) * (r ^ 2 * V / (2 + Real.log V) ^ 2) ≤
      Real.log (spun a b u v (doubled D J) (energy (N := N) a u v (doubled D J) h 0)
        (fun e => r * α e) / partition (energy (N := N) a u v J h 0)) := by
  obtain ⟨hl1,hl2,hl3⟩ := scale_bounds hV
  obtain ⟨hδ,hδ1⟩ := rate_bounds hV
  let L := 2 + Real.log V
  let δ := rate V
  let κ := stiff (N := N) a b c u v J h δ α
  let q := Real.exp (2 * K)
  have hL : 0 < L := by linarith
  have hv : 0 < V := by linarith
  have hκ0 : 0 ≤ κ := stiff_nonneg hab hac hbc hJ hh hδ.le α
  have hκ1 : κ ≤ 2 * (K * V) := stiff_le hab hbc hJ h0 h1 hK hJK hS hδ.le (by linarith)
  -- the number of doublings
  let j := ⌈Real.log (4 * V ^ 5) / Real.log 4⌉₊
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hj1 : 4 * V ^ 5 ≤ (4:ℝ) ^ j := by
    have h2 : Real.log (4 * V ^ 5) ≤ j * Real.log 4 := (div_le_iff₀ h4).mp (Nat.le_ceil _)
    rw [← Real.log_pow] at h2
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h2
  have hj2 : (j:ℝ) ≤ 4 * L := by
    have h2 : (j:ℝ) < Real.log (4 * V ^ 5) / Real.log 4 + 1 := Nat.ceil_lt_add_one (div_nonneg
      (Real.log_nonneg (by nlinarith [one_le_pow₀ (n := 5) hV])) h4.le)
    have h3 : Real.log (4 * V ^ 5) = Real.log 4 + 5 * Real.log V := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    have h5 : (5/4 : ℝ) ≤ Real.log 4 := by
      have h6 := Real.log_two_gt_d9
      have h7 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      linarith
    have h6 : Real.log (4 * V ^ 5) / Real.log 4 ≤ 1 + 4 * Real.log V := by
      rw [h3, div_le_iff₀ h4]
      nlinarith [Real.log_nonneg hV]
    simp only [L]
    linarith
  have hmain := spectator_gain (N := N) (u := u) (v := v) hab hac hbc hJ hh h0 h1 hφ hK hJK hV hS
    hδ hδ1 r j
  refine le_trans ?_ hmain
  change r ^ 2 / 2 * κ - 6 * q * (r ^ 2 * V / L ^ 2) ≤ (1 - loss δ) ^ (2 * j) * (r ^ 2 / 2 * κ) -
    r ^ 4 / 4 ^ j * (96 * δ ^ 3 * V ^ 4 * q + κ ^ 2 / 8)
  have hq1 : 2 * K + 1 ≤ q := Real.add_one_le_exp _
  have hq2 : 1 + 2 * K + (2 * K) ^ 2 / 2 ≤ q := Real.quadratic_le_exp_of_nonneg (by positivity)
  -- the loss of angle
  have hloss : 1 - 8 / L ^ 2 ≤ (1 - loss δ) ^ (2 * j) := by
    have h2 := one_add_mul_le_pow (a := -loss δ) (by linarith [loss_lt_half hδ hδ1]) (2 * j)
    have h3 : ((2 * j : ℕ) : ℝ) * loss δ ≤ 8 / L ^ 2 := by
      rw [show loss δ = (L ^ 3)⁻¹ from loss_rate hV]
      push_cast
      calc
        2 * (j:ℝ) * (L ^ 3)⁻¹ ≤ 2 * (4 * L) * (L ^ 3)⁻¹ := by gcongr
        _ = 8 / L ^ 2 := by
          field_simp
          ring
    rw [← sub_eq_add_neg] at h2
    linarith
  have hr2 : 0 ≤ r ^ 2 / 2 * κ := by positivity
  have hA := mul_le_mul_of_nonneg_right hloss hr2
  have hB : 8 / L ^ 2 * (r ^ 2 / 2 * κ) ≤ 4 * q * (r ^ 2 * V / L ^ 2) := by
    calc
      _ ≤ 8 / L ^ 2 * (r ^ 2 / 2 * (2 * (K * V))) := by gcongr
      _ = 8 * K * (r ^ 2 * V / L ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- the fourth order
  have hC : r ^ 4 / 4 ^ j * (96 * δ ^ 3 * V ^ 4 * q + κ ^ 2 / 8) ≤ 2 * q * (r ^ 2 * V / L ^ 2) := by
    have h2 : 96 * δ ^ 3 ≤ 1 := by
      have h3 : δ ^ 3 ≤ (1/32) ^ 3 := pow_le_pow_left₀ hδ.le hδ1 3
      norm_num at h3 ⊢
      linarith
    have hV2 : V ^ 2 ≤ V ^ 4 := pow_le_pow_right₀ hV (by norm_num)
    have h3 : κ ^ 2 / 8 ≤ V ^ 4 * q := by
      calc
        κ ^ 2 / 8 ≤ (2 * (K * V)) ^ 2 / 8 := by gcongr
        _ = K ^ 2 / 2 * V ^ 2 := by ring
        _ ≤ q * V ^ 4 := mul_le_mul (by nlinarith) hV2 (by positivity) (Real.exp_pos _).le
        _ = _ := mul_comm _ _
    have h5 : 96 * δ ^ 3 * V ^ 4 * q + κ ^ 2 / 8 ≤ 2 * (V ^ 4 * q) := by
      have h6 : 96 * δ ^ 3 * (V ^ 4 * q) ≤ 1 * (V ^ 4 * q) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    have h7 : L ^ 2 ≤ 4 * V ^ 2 := by
      calc
        L ^ 2 ≤ (2 * V) ^ 2 := pow_le_pow_left₀ hL.le hl3 2
        _ = _ := by ring
    have h8 : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
    calc
      _ ≤ r ^ 2 / (4 * V ^ 5) * (2 * (V ^ 4 * q)) := by gcongr
      _ = 2 * q * (r ^ 2 * V / (4 * V ^ 2)) := by
        field_simp
      _ ≤ _ := by gcongr
  have hD : (1 - 8 / L ^ 2) * (r ^ 2 / 2 * κ) = r ^ 2 / 2 * κ - 8 / L ^ 2 * (r ^ 2 / 2 * κ) := by ring
  rw [hD] at hA
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end

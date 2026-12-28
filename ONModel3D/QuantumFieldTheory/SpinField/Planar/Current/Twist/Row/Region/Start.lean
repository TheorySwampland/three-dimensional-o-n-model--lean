module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Count

/-! A power record of the physical price provides a susceptibility
record of smaller slope in the final fraction of the dyadic scales.
The chosen index still leaves a proportional distance to the end. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open Filter NonGaussian NonGaussian.Budget
open NonGaussian.Threshold (betaChi_pos)
open Critical (slidingConstant slidingConstant_pos)
open Scaling.Thermal.Length
open Scaling.Thermal.Length.Marked.Series (count_lower indices)

variable {l s n N : ℕ} {δ α a : ℝ}

/-- Rounding a physical radius down to a power of two costs only a
fixed factor from sliding. The exponent of the history is unchanged. -/
theorem dyadic_regular (hl : 4 ≤ l) :
    ∃ A : ℝ, 0 < A ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ s : ℕ, Record l s δ →
      Charge.Regular (X betaChi) (1+δ) A (2^(Nat.log 2 s)) := by
  obtain ⟨C,hC,hreg⟩ := regular hl
  have hc := zero_lt_one.trans_le hC
  have hK := slidingConstant_pos
  refine ⟨C * ((2:ℝ)^2 * slidingConstant), by positivity, ?_⟩
  intro δ hδ hδ' s hs t ht hts
  let r := 2^(Nat.log 2 s)
  have hr : 1 ≤ r := one_le_pow₀ (by decide : 1 ≤ (2:ℕ))
  have hrs : r ≤ s := Nat.pow_log_le_self 2 (Nat.ne_of_gt hs.pos)
  have hsr : s ≤ 2*r := by
    simpa only [r, pow_succ'] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hx := Scaling.Thermal.Length.positive hb s
  have hy : X betaChi s ≤ (2:ℝ)^2 * slidingConstant * X betaChi r :=
    (Scaling.Thermal.Length.mono hb hsr).trans (by
      simpa using Jump.scale hb hr (by decide : 1 ≤ 2))
  have ht' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (t:ℝ)/s)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg t) ht' (Nat.cast_le.mpr hrs))
    (by positivity : 0 ≤ 1+δ)
  refine (hreg δ hδ' s hs t ht (hts.trans hrs)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hh hc.le) hy hx.le (by positivity)).trans_eq ?_
  change _ = C * ((2:ℝ)^2 * slidingConstant) * ((t:ℝ)/r)^(1+δ) * X betaChi r
  ring

private theorem select {x : ℕ → ℝ} {C p ε M : ℝ}
    (hg : Growth x C) (hp : 0 ≤ p) (hε : 0 < ε)
    (hh : ∀ i ≤ n, x i - (p+ε)*i ≤ x n - (p+ε)*n + M)
    (hN : N ≤ n) (hM : M + (2+C) ≤ ε/2 * N) :
    ∃ m : ℕ, n-N ≤ m ∧ m ≤ n ∧ (ε/2)/(2+C) * N ≤ ((n-m:ℕ):ℝ) ∧ IsRecord x p m := by
  classical
  let E := (Finset.Ico (n-N+1) (n+1)).filter (· ∈ indices x p)
  have hC := hg.nonneg
  have h := count_lower hg hp hε hh (Nat.sub_le n N) le_rfl
  rw [← Nat.cast_sub (Nat.sub_le n N), Nat.sub_sub_self hN, sub_self, add_zero] at h
  change ε * N - M ≤ (2+C) * E.card at h
  have he : E.Nonempty := by
    by_contra h₀
    rw [Finset.not_nonempty_iff_eq_empty.mp h₀,Finset.card_empty,Nat.cast_zero,mul_zero] at h
    linarith only [h,hM,hC,mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) N)]
  let m := E.min' he
  have hm : m ∈ E := Finset.min'_mem E he
  obtain ⟨hm₁,hm₂⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
  have hm' : m ≤ n := by omega
  have he' : E.card ≤ n-m+1 := by
    have hi : E ⊆ Finset.Ico m (n+1) := by
      intro i hi
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le E _ hi,
        (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2⟩
    exact (Finset.card_le_card hi).trans_eq (by rw [Nat.card_Ico]; omega)
  refine ⟨m,by omega,hm',?_,(Finset.mem_filter.mp hm).2⟩
  have hu := h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he') (by positivity))
  rw [Nat.cast_add,Nat.cast_one] at hu
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hu,hM]

theorem start (hl : 4 ≤ l) (hδ : δ ≤ 1) (hα : 0 < α) (hαδ : α < δ)
    (ha : 0 < a) (ha' : a ≤ 1/4) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s : ℕ in atTop, Record l s δ →
      let n := Nat.log 2 s
      let N := ⌊a * (n:ℝ)⌋₊
      ∃ m : ℕ, n-N ≤ m ∧ m ≤ n ∧ c * (N:ℝ) ≤ ((n-m:ℕ):ℝ) ∧
        IsRecord (dyadicLog (X betaChi)) (1+α) m := by
  obtain ⟨A,hA,hreg⟩ := dyadic_regular hl
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hg := dyadic_upper hb
  have hc := hg.nonneg
  have hε := sub_pos.mpr hαδ
  have hn : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    exact (eventually_ge_atTop (2^k)).mono fun _ h => Nat.le_log_of_pow_le (by decide) h
  have hN := (tendsto_natCast_atTop_atTop.comp
    ((tendsto_nat_floor_mul_atTop a ha).comp hn)).const_mul_atTop (half_pos hε)
  refine ⟨((δ-α)/2)/(2+Real.logb 2 slidingConstant),by positivity,?_⟩
  filter_upwards [hN.eventually_ge_atTop
    (Real.logb 2 A + (2+Real.logb 2 slidingConstant))] with s hs hr
  let n := Nat.log 2 s
  have hn' : ⌊a * (n:ℝ)⌋₊ ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (Nat.floor_le (by positivity : 0 ≤ a * (n:ℝ))).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [ha']))
  refine select hg (by positivity) hε ?_ hn' hs
  intro i hi
  have hu := Long.Range.regular_log (ρ := -(1+δ)) (Scaling.Thermal.Length.positive hb)
    hA (by rw [neg_neg]; exact hreg δ (hα.trans hαδ).le hδ s hr) hi
  linarith only [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

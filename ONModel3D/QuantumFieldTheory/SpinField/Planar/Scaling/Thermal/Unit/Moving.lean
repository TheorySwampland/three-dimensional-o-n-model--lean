module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Positive

/-! Radius changes in temperature/unit.md (1) and dose/whole.md (1).
The second radius can be an arbitrary integer sequence, as long as
its ratio to the first converges to a positive number. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

open Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u v : ℕ → ℕ} {e a : ℝ}

/-- Antitonicity upgrades fixed multipliers to moving radii without
requiring a joint scaling law at distinct magnetic cluster points. -/
theorem Scale.moving (h : Scale ν u e) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop) (ha : 0 < a)
    (hv : Tendsto (fun i => (v i : ℝ) / u i) atTop (𝓝 a)) :
    Tendsto (fun i => p ν (v i) / p ν (u i)) atTop (𝓝 (a ^ (-e))) := by
  have hc := (Real.continuousAt_rpow_const a (-e) (.inl ha.ne')).tendsto
  have hp := hu.eventually_gt_atTop 0
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hb : ∀ᶠ b in 𝓝[>] a, x < b ^ (-e) :=
      (hc.mono_left nhdsWithin_le_nhds).eventually_const_lt hx
    obtain ⟨b,hb₁,hb₂⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and hb).exists
    have hba : a < b := hb₁
    filter_upwards [hp, hv.eventually_lt_const hba,
      (h b (ha.trans hba)).eventually_const_lt hb₂] with i hi h₁ h₂
    have hle : v i ≤ ⌊b * (u i : ℝ)⌋₊ :=
      Nat.le_floor ((div_lt_iff₀ (Nat.cast_pos.mpr hi)).mp h₁).le
    exact h₂.trans_le (div_le_div_of_nonneg_right (p_antitone hν hle) (p_nonneg ν _))
  · have hb : ∀ᶠ b in 𝓝[<] a, b ^ (-e) < x :=
      (hc.mono_left nhdsWithin_le_nhds).eventually_lt_const hx
    obtain ⟨b,hb₁,hb₂⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ha)).and hb).exists
    filter_upwards [hp, hv.eventually_const_lt hb₁.2,
      (h b hb₁.1).eventually_lt_const hb₂] with i hi h₁ h₂
    have hle : ⌊b * (u i : ℝ)⌋₊ ≤ v i :=
      Nat.cast_le.mp ((Nat.floor_le (mul_nonneg hb₁.1.le (Nat.cast_nonneg _))).trans
        ((lt_div_iff₀ (Nat.cast_pos.mpr hi)).mp h₁).le)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (p_antitone hν hle) (p_nonneg ν _)) h₂

theorem Scale.moving_T (h : Scale ν u e) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop) (ha : 0 < a)
    (hv : Tendsto (fun i => (v i : ℝ) / u i) atTop (𝓝 a)) :
    Tendsto (fun i => T ν (v i) / T ν (u i)) atTop (𝓝 (a ^ (3 - e))) := by
  rw [show 3 - e = (↑(3:ℕ) : ℝ) + -e by push_cast; ring, Real.rpow_add ha, Real.rpow_natCast]
  refine ((hv.pow 3).mul (h.moving hν hu ha hv)).congr fun i => ?_
  rw [T, T, div_pow, div_mul_div_comm]

/-- The transformed dose has the prescribed continuum limit and retains
the *same* inverse temperature on each sufficiently fine lattice. -/
theorem Scale.change_radius (h : Scale ν u e) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop) (ha : 0 < a)
    (hv : Tendsto (fun i => (v i : ℝ) / u i) atTop (𝓝 a))
    {q : ℕ → ℝ} {t : ℝ} (hq : Tendsto q atTop (𝓝 t)) :
    Tendsto (fun i => q i * (T ν (v i) / T ν (u i))) atTop (𝓝 (t * a ^ (3 - e))) ∧
    ∀ᶠ i in atTop, Thermal.temperature betaChi (T ν) (v i) (q i * (T ν (v i) / T ν (u i))) =
      Thermal.temperature betaChi (T ν) (u i) (q i) := by
  refine ⟨hq.mul (h.moving_T hν hu ha hv), ?_⟩
  filter_upwards [hv.eventually_const_lt ha] with i hi
  have hv' : 0 < v i := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hi)
  unfold Thermal.temperature
  rw [← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ (T_pos hν hv').ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

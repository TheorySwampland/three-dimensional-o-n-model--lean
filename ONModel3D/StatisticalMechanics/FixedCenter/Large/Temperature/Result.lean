module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature.Power
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature.Shift
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Result

/-! The response to a homogeneous field with one constant on a compact set of
inverse temperatures, uniform-phase-diagram/ordering/bubble.md, (1), and
ordering/circle.md, (1), and the resulting bound on the spontaneous
magnetization at nearby temperatures, uniform-phase-diagram/arm/thermal.md,
(3). The order of the two temperatures is arbitrary. For two components the
exponent is 1/69 before the reduction to the common value 1/125. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature

open MeasureTheory Filter LeeYang PhaseDiagram Response
open scoped Topology
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState fieldFactor fieldFactor_le
  fieldFactor_pos)

variable {N : ℕ+} {r₀ r₁ θ : ℝ}

theorem DyadicPower.of_le {θ' : ℝ} (hP : DyadicPower N r₀ r₁ θ) (hθ : θ' ≤ θ) :
    DyadicPower N r₀ r₁ θ' := by
  obtain ⟨C, hC, hb⟩ := hP
  refine ⟨C, hC, fun β hβ hz e h hh h1 => (hb β hβ hz e h hh h1).mono fun k hk => hk.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh h1 hθ) hC.le

/-- The exponent 1/125 for all `N ≥ 2`. For two components it uses the bound
on the energy fluctuations. -/
theorem dyadicPower_of_two_le (hN : 2 ≤ N.val) (hr : 0 < r₀)
    (hE : N = 2 → EnergyVariance N r₀ r₁) : DyadicPower N r₀ r₁ (1/125) := by
  rcases hN.eq_or_lt with h2 | h3
  · have he : N = 2 := PNat.eq h2.symm
    subst he
    exact (dyadicPower_two hr (hE rfl)).of_le (by norm_num)
  · exact dyadicPower_of_three_le h3 hr

/-- The power bound on every sequence of finite quotients whose kernels become
divisible by all integers. -/
theorem DyadicPower.exists_level_bound (hP : DyadicPower N r₀ r₁ θ) (hr : 0 ≤ r₀)
    (hθ : θ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ Set.Icc r₀ r₁, spontaneousMagnetization N β = 0 →
      ∀ (c : Covering) (e : Fin N) (h : ℝ), 0 < h → h ≤ 1 → ∀ᶠ n in atTop,
        magnetization (fieldState β (c.map n) e h) e ≤ C * h^θ := by
  obtain ⟨C, hC, hb⟩ := hP
  refine ⟨2 * C + 2, by positivity, fun β hβ' hz c e h hh h1 => ?_⟩
  have hβ : 0 ≤ β := hr.trans hβ'.1
  have hr : 0 < h^θ := by positivity
  have hrh : h ≤ h^θ := by
    have := Real.rpow_le_rpow_of_exponent_ge hh h1 hθ
    rwa [Real.rpow_one] at this
  change ∀ᶠ n in atTop, level β (c.map n) e h ≤ (2 * C + 2) * h^θ
  by_cases h2 : 1/2 < h
  · refine .of_forall fun n => (level_le_one _ β e h).trans ?_
    nlinarith only [mul_nonneg hC.le hr.le, hrh, h2]
  have h2 : 2 * h ≤ 1 := by linarith [not_lt.mp h2]
  have hsurf : ∀ᶠ k : ℕ in atTop, 18 * β / (h * 2^(k+2)) ≤ h^θ := by
    have ht : Tendsto (fun k : ℕ => 18 * β / (h * (2:ℝ)^(k+2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (((tendsto_pow_atTop_atTop_of_one_lt
        (by norm_num : (1:ℝ) < 2)).comp (tendsto_add_atTop_nat 2)).const_mul_atTop hh)
    exact (ht.eventually_lt_const hr).mono fun k hk => hk.le
  obtain ⟨k, hk1, hk2⟩ := ((hb β hβ' hz e (2*h) (by positivity) h2).and hsurf).exists
  filter_upwards [eventually_chart_injective c k] with n hn
  classical
  have hp : (2*h)^θ ≤ 2 * h^θ := by
    rw [Real.mul_rpow (by norm_num) hh.le]
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hθ
    rwa [Real.rpow_one] at this
  calc
    level β (c.map n) e h ≤ level β (dyadicProjection k) e (2*h) + 18 * β / (h * 2^(k+2)) :=
      level_transfer _ k e hβ hn hh
    _ ≤ C * (2*h)^θ + h^θ := add_le_add hk1 hk2
    _ ≤ C * (2 * h^θ) + h^θ := by gcongr
    _ ≤ _ := by linarith

/-- The change of the temperature costs a power of the difference. The scale
of the field balances the response at `β` with the mixed derivative. -/
theorem DyadicPower.exists_temperature_bound (hP : DyadicPower N r₀ r₁ θ) (hN : 2 ≤ N.val)
    (hr : 0 < r₀) (h0 : 0 < θ) (hE : EnergyVariance N r₀ r₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ Set.Icc r₀ r₁, ∀ β' ∈ Set.Icc r₀ r₁, spontaneousMagnetization N β = 0 →
      spontaneousMagnetization N β' ≤ C * |β' - β|^(6 * θ / (3 * θ + 5)) := by
  obtain ⟨C, hC, hb⟩ := hP
  obtain ⟨D, hD, hv⟩ := hE
  refine ⟨2 * C + D / 2 + 1, by positivity, fun β hβ β' hβ' hz => ?_⟩
  have hs : 0 < 3 * θ + 5 := by positivity
  let κ := 6 * θ / (3 * θ + 5)
  have hκ : 0 < κ := by positivity
  let d := |β' - β|
  change _ ≤ _ * d^κ
  rcases (abs_nonneg (β' - β)).eq_or_lt with hd0 | hd
  · have he : β' = β := by
      have := abs_eq_zero.mp hd0.symm
      linarith
    rw [he, hz]
    positivity
  change 0 < d at hd
  by_cases hd1 : 1 < d
  · refine (spontaneousMagnetization_mem_Icc N β').2.trans ?_
    have := Real.one_le_rpow hd1.le hκ.le
    nlinarith only [this, hC, hD]
  have hd1 : d ≤ 1 := not_lt.mp hd1
  let h := d^(6 / (3 * θ + 5))
  have hh : 0 < h := by positivity
  have h1 : h ≤ 1 := Real.rpow_le_one hd.le hd1 (by positivity)
  have hx : 0 < d^κ := by positivity
  have he1 : h^θ = d^κ := by
    simp only [h, κ]
    rw [← Real.rpow_mul hd.le]
    congr 1
    ring
  have he2 : (h^(-(5/6):ℝ) * d)^2 = d^κ := by
    have h2 : h^(-(5/6):ℝ) * d = d^(κ/2) := by
      simp only [h, κ]
      rw [← Real.rpow_mul hd.le, ← Real.rpow_add_one hd.ne']
      congr 1
      field_simp
      ring
    rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    norm_num
  let e : Fin N := ⟨0, by omega⟩
  let a : Fin N := ⟨1, hN⟩
  have ha : a ≠ e := Fin.ne_of_val_ne one_ne_zero
  obtain ⟨k, hk1, hk2⟩ := ((hb β hβ hz e h hh h1).and
    (eventually_spontaneous_le β' e hh h1 hx)).exists
  have h3 := sqrt_level_le (dyadicProjection k) ha hh hD.le hr.le
    (fun t ht => hv t ht h hh h1 k e) hβ hβ'
  have hn := level_nonneg (dyadicProjection k) (hr.le.trans hβ.1) ha hh
  have hn' := level_nonneg (dyadicProjection k) (hr.le.trans hβ'.1) ha hh
  have h4 : level β' (dyadicProjection k) e h ≤ 2 * (C * d^κ) + D / 2 * d^κ := by
    let S := Real.sqrt D / 2 * h^(-(5/6):ℝ) * d
    have h5 : S^2 = D / 4 * d^κ := by
      calc
        S^2 = Real.sqrt D ^ 2 / 4 * (h^(-(5/6):ℝ) * d)^2 := by
          simp only [S]
          ring
        _ = _ := by rw [Real.sq_sqrt hD.le, he2]
    have h6 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    rw [Real.sq_sqrt hn'] at h6
    change _ ≤ (Real.sqrt (level β (dyadicProjection k) e h) + S)^2 at h6
    rw [he1] at hk1
    nlinarith only [h6, h5, hk1, Real.sq_sqrt hn,
      sq_nonneg (Real.sqrt (level β (dyadicProjection k) e h) - S)]
  calc
    _ ≤ level β' (dyadicProjection k) e h + d^κ := hk2
    _ ≤ 2 * (C * d^κ) + D / 2 * d^κ + d^κ := by linarith
    _ = _ := by ring

section Compact

variable {K : Set ℝ}

theorem exists_interval (hK : IsCompact K) (hp : K ⊆ Set.Ioi 0) :
    ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ K ⊆ Set.Icc r₀ r₁ := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, 1, one_pos, by simp [h]⟩
  · exact ⟨sInf K, sSup K, hp (hK.sInf_mem h), fun x hx =>
      ⟨csInf_le hK.bddBelow hx, le_csSup hK.bddAbove hx⟩⟩

/-- The response bound with exponent 1/125 for all `N ≥ 2`, with one constant
on a compact set of inverse temperatures. Only the case `N = 2` uses the
bound on the energy fluctuations. -/
theorem exists_level_bound (hN : 2 ≤ N.val)
    (hE : N = 2 → ∀ r₀ r₁ : ℝ, 0 < r₀ → EnergyVariance N r₀ r₁)
    (hK : IsCompact K) (hp : K ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ K, spontaneousMagnetization N β = 0 →
      ∀ (c : Covering) (e : Fin N) (h : ℝ), 0 < h → h ≤ 1 → ∀ᶠ n in atTop,
        magnetization (fieldState β (c.map n) e h) e ≤ C * h^(1/125:ℝ) := by
  obtain ⟨r₀, r₁, hr, hs⟩ := exists_interval hK hp
  obtain ⟨C, hC, hb⟩ := (dyadicPower_of_two_le hN hr fun h => hE h r₀ r₁ hr).exists_level_bound
    hr.le (by norm_num)
  exact ⟨C, hC, fun β hβ => hb β (hs hβ)⟩

/-- For at least three components there is no further assumption. -/
theorem exists_level_bound_of_three_le (hN : 3 ≤ N.val) (hK : IsCompact K) (hp : K ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ K, spontaneousMagnetization N β = 0 →
      ∀ (c : Covering) (e : Fin N) (h : ℝ), 0 < h → h ≤ 1 → ∀ᶠ n in atTop,
        magnetization (fieldState β (c.map n) e h) e ≤ C * h^(1/125:ℝ) := by
  refine exists_level_bound (by omega) (fun h => ?_) hK hp
  rw [h] at hN
  exact absurd hN (by decide)

/-- The increase of the logarithm of the partition function. -/
theorem exists_factor_bound (hN : 2 ≤ N.val)
    (hE : N = 2 → ∀ r₀ r₁ : ℝ, 0 < r₀ → EnergyVariance N r₀ r₁)
    (hK : IsCompact K) (hp : K ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ K, spontaneousMagnetization N β = 0 →
      ∀ (c : Covering) (e : Fin N) (h : ℝ), 0 < h → h ≤ 1 → ∀ᶠ n in atTop,
        Real.log (fieldFactor β (c.map n) e h) ≤
          C * h^(126/125:ℝ) * Fintype.card (c.Cell n) := by
  obtain ⟨C, hC, hb⟩ := exists_level_bound hN hE hK hp
  refine ⟨C, hC, fun β hβ hz c e h hh h1 => ?_⟩
  filter_upwards [hb β hβ hz c e h hh h1] with n hn
  have h2 := Real.log_le_log (fieldFactor_pos β (c.map n) e h) (fieldFactor_le β (c.map n) e h)
  rw [Real.log_exp] at h2
  refine h2.trans ?_
  have h3 : h^(126/125:ℝ) = h * h^(1/125:ℝ) := by
    rw [show (126/125:ℝ) = 1 + 1/125 by norm_num, Real.rpow_add hh, Real.rpow_one]
  rw [h3]
  have hc : (0:ℝ) ≤ Fintype.card (c.Cell n) := Nat.cast_nonneg _
  calc
    _ ≤ h * (Fintype.card (c.Cell n) * (C * h^(1/125:ℝ))) := by gcongr
    _ = _ := by ring

/-- The bound for every infinite-volume limit of the states in a field. -/
theorem exists_limit_bound (hN : 2 ≤ N.val)
    (hE : N = 2 → ∀ r₀ r₁ : ℝ, 0 < r₀ → EnergyVariance N r₀ r₁)
    (hK : IsCompact K) (hp : K ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ K, spontaneousMagnetization N β = 0 →
      ∀ (c : Covering) (e : Fin N) (h : ℝ), 0 < h → h ≤ 1 →
        ∀ ν : ProbabilityMeasure (SpinConfiguration N),
          MapClusterPt ν atTop (fun n => fieldState β (c.map n) e h) →
            magnetization ν e ≤ C * h^(1/125:ℝ) := by
  obtain ⟨C, hC, hb⟩ := exists_level_bound hN hE hK hp
  refine ⟨C, hC, fun β hβ hz c e h hh h1 ν hν => ?_⟩
  have hc : Continuous fun ν : ProbabilityMeasure (SpinConfiguration N) => magnetization ν e := by
    simp only [magnetization_apply]
    exact ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_, (EuclideanSpace.proj e).continuous.comp (continuous_spin N 0)⟩ :
        C(SpinConfiguration N, ℝ))
  have hs := isClosed_le hc (continuous_const (y := C * h^(1/125:ℝ)))
  have hm : ν ∈ closure {μ : ProbabilityMeasure (SpinConfiguration N) |
      magnetization μ e ≤ C * h^(1/125:ℝ)} :=
    mem_closure_iff_clusterPt.mpr
      (ClusterPt.mono hν (le_principal_iff.mpr (hb β hβ hz c e h hh h1)))
  rw [hs.closure_eq] at hm
  exact hm

/-- The spontaneous magnetization near a temperature at which it vanishes,
with one constant on a compact set and in both directions. -/
theorem exists_temperature_bound (hN : 2 ≤ N.val)
    (hE : ∀ r₀ r₁ : ℝ, 0 < r₀ → EnergyVariance N r₀ r₁)
    (hK : IsCompact K) (hp : K ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ K, ∀ β' ∈ K, spontaneousMagnetization N β = 0 →
      spontaneousMagnetization N β' ≤ C * |β' - β|^(3/314:ℝ) := by
  obtain ⟨r₀, r₁, hr, hs⟩ := exists_interval hK hp
  obtain ⟨C, hC, hb⟩ := (dyadicPower_of_two_le hN hr fun _ => hE r₀ r₁ hr).exists_temperature_bound
    hN hr (by norm_num) (hE r₀ r₁ hr)
  refine ⟨C, hC, fun β hβ β' hβ' hz => (hb β (hs hβ) β' (hs hβ') hz).trans_eq ?_⟩
  norm_num

/-- The larger exponent 1/58 for two components. -/
theorem exists_temperature_bound_two (hE : ∀ r₀ r₁ : ℝ, 0 < r₀ → EnergyVariance 2 r₀ r₁)
    (hK : IsCompact K) (hp : K ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ K, ∀ β' ∈ K, spontaneousMagnetization 2 β = 0 →
      spontaneousMagnetization 2 β' ≤ C * |β' - β|^(1/58:ℝ) := by
  obtain ⟨r₀, r₁, hr, hs⟩ := exists_interval hK hp
  obtain ⟨C, hC, hb⟩ := (dyadicPower_two hr (hE r₀ r₁ hr)).exists_temperature_bound
    le_rfl hr (by norm_num) (hE r₀ r₁ hr)
  refine ⟨C, hC, fun β hβ β' hβ' hz => (hb β (hs hβ) β' (hs hβ') hz).trans_eq ?_⟩
  norm_num

end Compact

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature
end

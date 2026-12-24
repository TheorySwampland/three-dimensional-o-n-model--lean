module

public import ONModel3D.StatisticalMechanics.Stiffness.Window.Limit
public import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Limit

/-! At zero magnetization the exponential moment of finitely many kinds of cube
functions, placed at arbitrary positions with a small common factor `s`,
exceeds the exponential of the mean by at most `s ε` per site,
continuity/pressure-stiffness.md, section 1. The bound is uniform in the
positions, the kinds and all fine quotients. No rate is asserted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window

open Filter MeasureTheory PhaseDiagram LeeYang
open scoped Topology
open FixedCenter.Large (action Covering)
open FixedCenter.Large.Angle (cube chart mean_action mean_action_shift)

variable {N : ℕ+} {β : ℝ} {m : ℕ} {Θ : Type}

/-- The absolute deviation of a conditional mean from the reference mean. -/
def deviation (β : ℝ) (Λ : Finset Site) (F : C(Pattern N (cube m), ℝ)) :
    C(SpinConfiguration N, ℝ) :=
  ⟨fun σ => |resample β Λ (observe F) σ - ∫ τ, observe F τ ∂(isotropicState N β).toMeasure|,
    ((continuous_resample β Λ (observe F)).sub continuous_const).abs⟩

/-- A small multiple of the placed energy changes the resampling identity by little. -/
theorem exists_defect_small [Finite Θ] (C c : Θ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 ≤ s → s ≤ s₀ → ∀ θ, C θ * (Real.exp (s * c θ) - 1) ≤ ε := by
  have h : ∀ᶠ s : ℝ in 𝓝 0, ∀ θ, C θ * (Real.exp (s * c θ) - 1) < ε := by
    rw [eventually_all]
    intro θ
    have hc : Continuous fun s : ℝ => C θ * (Real.exp (s * c θ) - 1) := by fun_prop
    exact (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r / 2, half_pos hr, fun s h0 h1 θ => (hb ?_ θ).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

theorem observe_chart {T : Type} [AddCommGroup T] (p : Site →+ T) (F : C(Pattern N (cube m), ℝ))
    (x : T) (η : PeriodicConfig N T) :
    observe F (extendPeriod p (torusShift x η)) = F (η ∘ chart p m x) := rfl

/-- The mean of the placed functions under the tilted law, from the resampling
identity and the deviation of the conditional means. -/
theorem integral_load_le {T : Type} [AddCommGroup T] [Fintype T] [Fintype Θ] {p : Site →+ T}
    {Y : Θ → C(↥(cube m) → Spin N, ℝ)} {Λ : Θ → Finset Site} {b ε : ℝ}
    (ρ : ProbabilityMeasure (PeriodicConfig N T))
    (h1 : ∀ θ x, |∫ η, defect β (Λ θ) (S := cube m) (Y θ) (extendPeriod p (torusShift x η))
      ∂ρ.toMeasure| ≤ ε)
    (h2 : ∀ θ, ∫ σ, deviation β (Λ θ) (Y θ) σ ∂(orbitState p ρ).toMeasure ≤ b)
    (P : Finset T) (τ : T → Θ) :
    (∑ x ∈ P, ∫ η, Y (τ x) (η ∘ chart p m x) ∂ρ.toMeasure) ≤
      (∑ x ∈ P, ((∫ σ, observe (S := cube m) (Y (τ x)) σ ∂(isotropicState N β).toMeasure) + ε)) +
        Fintype.card T * (Fintype.card Θ * b) := by
  let ν (θ : Θ) := ∫ σ, observe (S := cube m) (Y θ) σ ∂(isotropicState N β).toMeasure
  let D (θ : Θ) (x : T) := ∫ η, deviation β (Λ θ) (Y θ) (extendPeriod p (torusShift x η)) ∂ρ.toMeasure
  have cs (x : T) : Continuous fun η : PeriodicConfig N T => extendPeriod p (torusShift x η) :=
    (continuous_extendPeriod N p).comp (continuous_torusShift N x)
  have hD (θ x) : 0 ≤ D θ x := integral_nonneg fun _ => abs_nonneg _
  have hx (x : T) : (∫ η, Y (τ x) (η ∘ chart p m x) ∂ρ.toMeasure) ≤ ν (τ x) + ε + D (τ x) x := by
    have i1 := integrable_torus ρ ((defect β (Λ (τ x)) (S := cube m) (Y (τ x))).continuous.comp (cs x))
    have i2 := integrable_torus ρ ((deviation β (Λ (τ x)) (Y (τ x))).continuous.comp (cs x))
    have i3 := (i1.add i2).add (integrable_const (ν (τ x)))
    have hle := integral_mono (integrable_torus ρ ((Y (τ x)).continuous.comp
      (continuous_chart p m x))) i3 fun η => by
        have h := le_abs_self (resample β (Λ (τ x)) (observe (S := cube m) (Y (τ x)))
          (extendPeriod p (torusShift x η)) - ν (τ x))
        change observe (S := cube m) (Y (τ x)) (extendPeriod p (torusShift x η)) ≤
          (observe (S := cube m) (Y (τ x)) (extendPeriod p (torusShift x η)) -
            resample β (Λ (τ x)) (observe (S := cube m) (Y (τ x))) _) + |_| + ν (τ x)
        linarith
    refine hle.trans ?_
    rw [integral_add' (i1.add i2) (integrable_const _), integral_add' i1 i2, integral_const,
      probReal_univ, one_smul]
    have h := (abs_le.mp (h1 (τ x) x)).2
    simp only [Function.comp_apply]
    change _ + D (τ x) x + _ ≤ _
    linarith
  refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  calc (∑ x ∈ P, D (τ x) x) ≤ ∑ x ∈ P, ∑ θ, D θ x := Finset.sum_le_sum fun x _ =>
        Finset.single_le_sum (f := fun θ => D θ x) (fun θ _ => hD θ x) (Finset.mem_univ _)
    _ ≤ ∑ x, ∑ θ, D θ x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
        fun x _ _ => Finset.sum_nonneg fun θ _ => hD θ x
    _ = ∑ θ, Fintype.card T * ∫ σ, deviation β (Λ θ) (Y θ) σ ∂(orbitState p ρ).toMeasure := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun θ _ => sum_integral_shift p ρ (deviation β _ _).continuous
    _ ≤ ∑ _θ : Θ, Fintype.card T * b := Finset.sum_le_sum fun θ _ =>
        mul_le_mul_of_nonneg_left (h2 θ) (Nat.cast_nonneg _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- The window estimate, uniform over all quotients whose kernel is divisible by `q`. -/
theorem exists_window [Finite Θ] (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    {Y : Θ → (↥(cube m) → Spin N) → ℝ} (hY : ∀ θ, Continuous (Y θ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ q : ℕ, 0 < q ∧ ∀ (T : Type) [AddCommGroup T] [Fintype T] (p : Site →+ T),
      (∀ x, p x = 0 → ∀ k, (q : ℤ) ∣ x k) → ∀ s, 0 ≤ s → s ≤ s₀ → ∀ (P : Finset T) (τ : T → Θ),
        Real.log (mean (action (N := N) β p) fun σ =>
          Real.exp (s * ∑ x ∈ P, Y (τ x) (σ ∘ chart p m x))) ≤
        s * (∑ x ∈ P, mean (action (N := N) β p) fun σ => Y (τ x) (σ ∘ chart p m x)) +
          Fintype.card T * (s * ε) := by
  classical
  have := Fintype.ofFinite Θ
  let Z (θ : Θ) : C(↥(cube m) → Spin N, ℝ) := ⟨Y θ, hY θ⟩
  let A := ∑ θ, ‖Z θ‖
  have hA (θ ω) : |Z θ ω| ≤ A := ((Z θ).norm_coe_le_norm ω).trans
    (Finset.single_le_sum (f := fun θ => ‖Z θ‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ θ))
  let K : ℝ := Fintype.card Θ
  have hK : 0 ≤ K := Nat.cast_nonneg _
  let b := ε / (8 * (K + 1))
  have hb : 0 < b := by positivity
  have hKb : K * (2 * b) ≤ ε / 4 := by
    have : K * (2 * b) = ε / 4 * (K / (K + 1)) := by simp only [b]; field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨ht, hg, -⟩ := isotropicState_spec N β
  have hpure := stationary_pure_of_zero hβ hz ht hg
  choose r hr using fun θ => exists_resample_near hpure hg (S := cube m) (Z θ) hb
  obtain ⟨s₁, hs₁, h₁⟩ := exists_defect_small (fun θ => 2 * ‖observe (S := cube m) (Z θ)‖)
    (fun θ => ((m^3 * (box (r θ)).card : ℕ) : ℝ) * A) (show 0 < ε / 4 by positivity)
  obtain ⟨s₂, hs₂, q₂, hq₂, h₂⟩ := exists_orbit_near hβ hz hA
    (fun θ => deviation β (box (r θ)) (Z θ)) hb
  obtain ⟨s₃, hs₃, q₃, hq₃, h₃⟩ := exists_orbit_near hβ hz hA
    (fun θ => observe (S := cube m) (Z θ)) (show 0 < ε / 4 by positivity)
  choose q₄ hq₄ h₄ using fun θ => exists_injOn (neighborhood (box (r θ)) ∪ cube m)
  refine ⟨min s₁ s₂, lt_min hs₁ hs₂, q₂ * q₃ * ∏ θ, q₄ θ, Nat.mul_pos (Nat.mul_pos hq₂ hq₃)
    (Finset.prod_pos fun θ _ => hq₄ θ), fun T _ _ p hp s h0 hs P τ => ?_⟩
  have hdiv {a : ℕ} (ha : a ∣ q₂ * q₃ * ∏ θ, q₄ θ) (x : Site) (hx : p x = 0) (k : Fin 3) :
      (a : ℤ) ∣ x k := (Int.natCast_dvd_natCast.mpr ha).trans (hp x hx k)
  let ρ := loadLaw β p (load Z p P τ s)
  have hdef (θ x) : |∫ η, defect β (box (r θ)) (S := cube m) (Z θ)
      (extendPeriod p (torusShift x η)) ∂ρ.toMeasure| ≤ ε / 4 :=
    (abs_integral_defect_load_le (h₄ θ T p (hdiv ((Finset.dvd_prod_of_mem q₄
      (Finset.mem_univ θ)).trans (Dvd.intro_left _ rfl)))) (Z θ) hA h0 P τ x).trans
        (h₁ s h0 (hs.trans (min_le_left _ _)) θ)
  have hdev (θ) : ∫ σ, deviation β (box (r θ)) (Z θ) σ ∂(orbitState p ρ).toMeasure ≤ 2 * b := by
    have h := (abs_le.mp (h₂ T p (hdiv ((Dvd.intro _ rfl).trans (Dvd.intro _ rfl))) s h0
      (hs.trans (min_le_right _ _)) P τ θ)).2
    have h' : (∫ σ, deviation β (box (r θ)) (Z θ) σ ∂(isotropicState N β).toMeasure) ≤ b := hr θ
    linarith
  have hmean (θ x) : (∫ σ, observe (S := cube m) (Z θ) σ ∂(isotropicState N β).toMeasure) ≤
      mean (action (N := N) β p) (fun σ => Y θ (σ ∘ chart p m x)) + ε / 4 := by
    have h := (abs_le.mp (h₃ T p (hdiv ((Dvd.intro_left _ rfl).trans (Dvd.intro _ rfl))) 0 le_rfl
      hs₃.le ∅ τ θ)).1
    have hl : loadLaw β p (load Z p ∅ τ 0) = torusLaw N β p := by
      refine Subtype.ext ?_
      have h0 : ⇑(load Z p ∅ τ 0) = fun _ => (0:ℝ) := funext fun η => zero_mul _
      change (torusLaw N β p).toMeasure.tilted _ = (torusLaw N β p).toMeasure
      rw [h0, tilted_const]
    have ho : (∫ σ, observe (S := cube m) (Z θ) σ ∂(orbitState p (torusLaw N β p)).toMeasure) =
        mean (action (N := N) β p) (fun σ => Y θ (σ ∘ chart p m x)) := by
      have hc : Continuous fun η => observe (S := cube m) (Z θ) (extendPeriod p η) :=
        (observe (S := cube m) (Z θ)).continuous.comp (continuous_extendPeriod N p)
      rw [integral_orbitState p _ (observe (S := cube m) (Z θ)).continuous, mean_action]
      simp only [(stationary_torusLaw N β p).integral_shift _ hc]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀
        (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := T)))]
      exact ((stationary_torusLaw N β p).integral_shift x hc).symm
    rw [hl, ho] at h
    linarith
  have hT : (0:ℝ) ≤ Fintype.card T := Nat.cast_nonneg _
  have hP : (P.card : ℝ) ≤ Fintype.card T := Nat.cast_le.mpr (Finset.card_le_univ P)
  have hmain := integral_load_le ρ hdef hdev P τ
  let S := ∑ x ∈ P, mean (action (N := N) β p) fun σ => Y (τ x) (σ ∘ chart p m x)
  have hsum : (∑ x ∈ P, ((∫ σ, observe (S := cube m) (Z (τ x)) σ
      ∂(isotropicState N β).toMeasure) + ε / 4)) ≤ S + P.card * (ε / 2) := by
    have h := Finset.sum_le_sum fun x (_ : x ∈ P) => add_le_add_left (hmean (τ x) x) (ε / 4)
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [S]
    ring
  have h5 := mul_le_mul_of_nonneg_right hP (show 0 ≤ ε / 2 by positivity)
  have h6 := mul_le_mul_of_nonneg_left hKb hT
  have h7 : (0:ℝ) ≤ Fintype.card T * ε := by positivity
  have hfin : (∑ x ∈ P, ∫ η, Z (τ x) (η ∘ chart p m x) ∂ρ.toMeasure) ≤
      S + Fintype.card T * ε := by
    refine hmain.trans ?_
    linarith
  have he : (∫ η, load Z p P τ s η ∂ρ.toMeasure) =
      s * ∑ x ∈ P, ∫ η, Z (τ x) (η ∘ chart p m x) ∂ρ.toMeasure :=
    (integral_const_mul _ _).trans (congrArg _ (integral_finsetSum P fun x _ =>
      integrable_torus ρ ((Z (τ x)).continuous.comp (continuous_chart p m x))))
  rw [mean_action]
  refine (log_load_le β p (load Z p P τ s)).trans (he.trans_le
    ((mul_le_mul_of_nonneg_left hfin h0).trans (le_of_eq ?_)))
  ring

/-- The window estimate along every covering, with a common range of the factor. -/
theorem exists_window_covering [Finite Θ] (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    {Y : Θ → (↥(cube m) → Spin N) → ℝ} (hY : ∀ θ, Continuous (Y θ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 ≤ s → s ≤ s₀ → ∀ c : Covering, ∀ᶠ n in atTop,
      ∀ (P : Finset (c.Cell n)) (τ : c.Cell n → Θ),
        Real.log (mean (action (N := N) β (c.map n)) fun σ =>
          Real.exp (s * ∑ x ∈ P, Y (τ x) (σ ∘ chart (c.map n) m x))) ≤
        s * (∑ x ∈ P, mean (action (N := N) β (c.map n)) fun σ =>
          Y (τ x) (σ ∘ chart (c.map n) m x)) + Fintype.card (c.Cell n) * (s * ε) := by
  obtain ⟨s₀, hs₀, q, hq, h⟩ := exists_window hβ hz hY hε
  exact ⟨s₀, hs₀, fun s h0 hs c => (c.fine q hq).mono fun n hn => h _ _ hn s h0 hs⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window
end

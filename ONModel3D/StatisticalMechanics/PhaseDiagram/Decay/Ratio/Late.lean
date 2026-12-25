module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Result
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! The normalized amplitude of the second charge does not increase by more than
a factor tending to one between any two late scales, summable/vanish.md (2).
The upper half `θ ≤ 1` of arrival/ratio.md (1) at a single point: the reading of
two equal legs at the origin and one leg at the first scale is transported to
the second scale by its flux, and the defect of the origin is positive on the
difference of the two normalized windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open Finset Filter MeasureTheory
open Duration (Window window windowed two unit)
open scoped ComplexConjugate Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
  {μ e : ℕ → ℝ}

/-- Two legs at the origin and one opposite leg at the scale `a`. -/
def fork (i j : Fin N) (a : ℕ) (σ : SpinConfiguration N) : ℂ :=
  window i j (unit 0) σ ^ 2 * conj (window i j (wave a) σ)

/-- Four legs, two at the origin and two at given scales. -/
def cross (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b : ℕ) : ℝ :=
  windowed i j ν {unit 0, unit 0} {wave a, wave b} / 2

/-- The smooth reading at comparable scales, plateau/drift.md (3). -/
def Smooth (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ v : ℝ, 0 < v ∧ Tendsto (fun a => two i j ν (unit 0) (wave a)) atTop (𝓝 v) ∧
    ∀ k : ℕ, Tendsto (fun a => cross i j ν a (a + k) / relative i j ν a) atTop (𝓝 (v ^ 2))

/-- The reflected squares of the fork in units of the second charge, from the exchange of
labels, large-charge/labelexchange.md (5). -/
def Narrow (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ (C : ℝ) (q : ℕ), ∀ᶠ a : ℕ in atTop,
    sixfold ν (fork i j a) (2 ^ (a + q + 4)) ≤ C * relative i j ν a ^ 2

theorem fork_local (a : ℕ) : IsLocal i j (fork i j a) (2 ^ (a + 2)) := by
  refine triple_local (unit 0) (wave a) ?_ ?_
  · refine Finsupp.support_single_subset.trans ?_
    simp [box]
  · intro x hx
    by_contra hb
    rw [Finsupp.mem_support_iff, wave_apply, ite_eq_right hb] at hx
    exact hx rfl

theorem against_fork (a b : ℕ) :
    against i j ν (fork i j a) (wave b) = 2 * cross i j ν a b := by
  rw [cross, windowed_eq, fourth, re_integral (continuous_fourth i j _ _ _), against]
  rw [mul_div_cancel₀ _ (two_ne_zero)]
  exact integral_congr_ae (.of_forall fun σ => by simp only [fork, mul_assoc])

/-- The remaining cost of the scales. -/
def rest (μ : ℕ → ℝ) (l : ℕ) : ℝ := ∑' n, μ (n + l)

theorem rest_tendsto (μ : ℕ → ℝ) : Tendsto (rest μ) atTop (𝓝 0) := tendsto_sum_nat_add μ

theorem interval_le_rest (h0 : ∀ l, 0 ≤ μ l) (hμ : Summable μ) (l b : ℕ) :
    ∑ n ∈ Ico l b, μ n ≤ rest μ l := by
  rw [sum_Ico_eq_sum_range]
  simp only [add_comm l]
  exact ((summable_nat_add_iff l).mpr hμ).sum_le_tsum _ fun n _ => h0 _

theorem single_le_rest (h0 : ∀ l, 0 ≤ μ l) (hμ : Summable μ) {l b : ℕ} (hb : l ≤ b) :
    μ b ≤ rest μ l := by
  refine le_trans ?_ (interval_le_rest h0 hμ l (b + 1))
  exact single_le_sum (f := μ) (fun n _ => h0 n) (mem_Ico.mpr ⟨hb, Nat.lt_succ_self b⟩)

/-- The change of the reading of a local observable of charge one between two scales beyond
its range is paid by the costs of the scales between them. -/
theorem transport_interval (hc : IsCost i j ν μ e) {C : ℝ}
    (ht : ∀ (U : SpinConfiguration N → ℂ) (m : ℕ), IsLocal i j U (2 ^ m) → ∀ l, m + 4 ≤ l →
      let B := sixfold ν U (2 ^ (m + 2))
      0 ≤ Radial.flux (own ν U) l ∧ Radial.flux (own ν U) l ≤ C * B ∧
      Radial.flux (own ν U) (l + 1) ≤ Radial.flux (own ν U) l ∧
      (Radial.flux (signal i j ν U) l - Radial.flux (signal i j ν U) (l + 1)) ^ 2 ≤
        (Radial.flux (own ν U) l - Radial.flux (own ν U) (l + 1)) *
          (Radial.flux (charge i j 1 ν) l - Radial.flux (charge i j 1 ν) (l + 1)) ∧
      (against i j ν U (wave l) - Radial.flux (signal i j ν U) l) ^ 2 ≤ C * B * e l)
    {U : SpinConfiguration N → ℂ} {m : ℕ} (hU : IsLocal i j U (2 ^ m)) {l b : ℕ}
    (hl : m + 4 ≤ l) (hb : l ≤ b) :
    |against i j ν U (wave b) - against i j ν U (wave l)| ≤
      3 * √(C * sixfold ν U (2 ^ (m + 2)) * ∑ n ∈ Ico l b, μ n) := by
  rcases hb.eq_or_lt with rfl | hlt
  · simp
  have h0 (n : ℕ) : 0 ≤ μ n := (hc.error n).trans (hc.left n)
  set B := C * sixfold ν U (2 ^ (m + 2))
  have hB : 0 ≤ B := by
    obtain ⟨h1, h2, _⟩ := ht U m hU l hl
    exact h1.trans h2
  set S := ∑ n ∈ Ico l b, μ n
  have hsingle (n : ℕ) (hn : n ∈ Ico l b) : μ n ≤ S := single_le_sum (f := μ) (fun n _ => h0 n) hn
  have hend (n : ℕ) (hn : l ≤ n) (he : e n ≤ S) :
      |against i j ν U (wave n) - Radial.flux (signal i j ν U) n| ≤ √(B * S) := by
    refine Real.abs_le_sqrt ((ht U m hU n (hl.trans hn)).2.2.2.2.trans ?_)
    exact mul_le_mul_of_nonneg_left he hB
  have hmid : |Radial.flux (signal i j ν U) l - Radial.flux (signal i j ν U) b| ≤
      √(B * S) := by
    set P := Radial.flux (signal i j ν U)
    set L := Radial.flux (own ν U)
    set F := Radial.flux (charge i j 1 ν)
    rw [← telescope P hb]
    calc _ ≤ ∑ n ∈ Ico l b, |P n - P (n + 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Ico l b, √(L n - L (n + 1)) * √(F n - F (n + 1)) := by
          refine sum_le_sum fun n hn => ?_
          obtain ⟨_, _, h3, h4, _⟩ := ht U m hU n (hl.trans (mem_Ico.mp hn).1)
          rw [← Real.sqrt_mul (sub_nonneg.mpr h3)]
          exact Real.abs_le_sqrt h4
      _ ≤ √(∑ n ∈ Ico l b, (L n - L (n + 1))) * √(∑ n ∈ Ico l b, (F n - F (n + 1))) :=
by
          have hm (n : ℕ) (hn : n ∈ Ico l b) : max 0 (L n - L (n + 1)) = L n - L (n + 1) :=
            max_eq_right (sub_nonneg.mpr (ht U m hU n (hl.trans (mem_Ico.mp hn).1)).2.2.1)
          have h := Real.sum_sqrt_mul_sqrt_le (Ico l b)
            (f := fun n => max 0 (L n - L (n + 1))) (g := fun n => F n - F (n + 1))
            (fun n => le_max_left _ _) (fun n => sub_nonneg.mpr (hc.antitone (Nat.le_succ n)))
          rw [sum_congr rfl hm, sum_congr rfl fun n hn => by rw [hm n hn]] at h
          exact h
      _ ≤ √B * √S := by
          refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
          · rw [telescope L hb]
            have h1 := (ht U m hU l hl).2.1
            have h2 := (ht U m hU b (hl.trans hb)).1
            exact (sub_le_self _ h2).trans h1
          · exact sum_le_sum fun n _ => hc.drop n
      _ = _ := (Real.sqrt_mul hB _).symm
  have h1 := hend b hb (by
    have h := hc.right (b - 1)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact h.trans (hsingle _ (mem_Ico.mpr ⟨by omega, by omega⟩)))
  have h2 := hend l le_rfl ((hc.left l).trans (hsingle _ (mem_Ico.mpr ⟨le_rfl, hlt⟩)))
  rw [abs_le] at h1 h2 hmid ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hmid.1, hmid.2]

/-- The reading of a local observable of charge one hardly changes beyond its range. -/
theorem transport (hc : IsCost i j ν μ e) {C : ℝ}
    (ht : ∀ (U : SpinConfiguration N → ℂ) (m : ℕ), IsLocal i j U (2 ^ m) → ∀ l, m + 4 ≤ l →
      let B := sixfold ν U (2 ^ (m + 2))
      0 ≤ Radial.flux (own ν U) l ∧ Radial.flux (own ν U) l ≤ C * B ∧
      Radial.flux (own ν U) (l + 1) ≤ Radial.flux (own ν U) l ∧
      (Radial.flux (signal i j ν U) l - Radial.flux (signal i j ν U) (l + 1)) ^ 2 ≤
        (Radial.flux (own ν U) l - Radial.flux (own ν U) (l + 1)) *
          (Radial.flux (charge i j 1 ν) l - Radial.flux (charge i j 1 ν) (l + 1)) ∧
      (against i j ν U (wave l) - Radial.flux (signal i j ν U) l) ^ 2 ≤ C * B * e l)
    {U : SpinConfiguration N → ℂ} {m : ℕ} (hU : IsLocal i j U (2 ^ m)) {l b : ℕ}
    (hl : m + 4 ≤ l) (hb : l ≤ b) :
    |against i j ν U (wave b) - against i j ν U (wave l)| ≤
      3 * √(C * sixfold ν U (2 ^ (m + 2)) * rest μ l) := by
  have h0 (n : ℕ) : 0 ≤ μ n := (hc.error n).trans (hc.left n)
  have hB : 0 ≤ C * sixfold ν U (2 ^ (m + 2)) := by
    obtain ⟨h1, h2, _⟩ := ht U m hU l hl
    exact h1.trans h2
  refine (transport_interval hc ht hU hl hb).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (interval_le_rest h0 hc.summable l b) hB)

/-- The defect of the origin is positive on the difference of two normalized windows. -/
theorem cross_le (hp : Positive i j ν) {a b : ℕ} (hb : two i j ν (unit 0) (wave b) ≠ 0) :
    (two i j ν (unit 0) (wave a) / two i j ν (unit 0) (wave b)) ^ 2 * cross i j ν b b ≤
      2 * (two i j ν (unit 0) (wave a) / two i j ν (unit 0) (wave b)) * cross i j ν a b -
        cross i j ν a a := by
  set r := two i j ν (unit 0) (wave a) / two i j ν (unit 0) (wave b) with hr
  have hu : (0 : Window) ≤ unit 0 := Finsupp.single_nonneg.mpr zero_le_one
  have h := hp (unit 0) (r • wave b - wave a) hu
  have he : defect i j ν (unit 0) (r • wave b - wave a) (r • wave b - wave a) =
      r ^ 2 * defect i j ν (unit 0) (wave b) (wave b) -
        2 * r * defect i j ν (unit 0) (wave a) (wave b) +
        defect i j ν (unit 0) (wave a) (wave a) := by
    simp only [← defectForm_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul]
    simp only [defectForm_apply, defect_comm i j ν (unit 0) (wave b) (wave a)]
    ring
  have hv : r * two i j ν (unit 0) (wave b) = two i j ν (unit 0) (wave a) :=
    div_mul_cancel₀ _ hb
  rw [he] at h
  simp only [defect] at h
  change 0 ≤ r ^ 2 * (_ - cross i j ν b b) - 2 * r * (_ - cross i j ν a b) +
    (_ - cross i j ν a a) at h
  clear_value r
  linear_combination h + (r * two i j ν (unit 0) (wave b) - two i j ν (unit 0) (wave a)) * hv

/-- The amplitudes of the second charge at a fixed number of steps are asymptotically equal. -/
theorem near_tendsto (hpos : ∀ n, 0 < relative i j ν n) (hu : Steady i j ν) (k : ℕ) :
    Tendsto (fun a => relative i j ν (a + k) / relative i j ν a) atTop (𝓝 1) := by
  induction k with
  | zero => exact tendsto_const_nhds.congr fun a => (div_self (hpos a).ne').symm
  | succ k ih =>
    have h1 := ((tendsto_add_atTop_iff_nat k).mpr hu).mul ih
    rw [one_mul] at h1
    exact h1.congr fun a => div_mul_div_cancel₀ (hpos (a + k)).ne'

/-- Between any two late scales the amplitude of the second charge does not grow,
summable/vanish.md (2). -/
theorem late_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hp : Positive i j ν)
    (hc : IsCost i j ν μ e) (ht : Transfer i j ν e) (hs : Smooth i j ν) (hw : Narrow i j ν)
    (hu : Steady i j ν) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ∀ b, a ≤ b → relative i j ν b ≤ (1 + ε) * relative i j ν a := by
  obtain ⟨C, _, ht⟩ := ht
  obtain ⟨v, hv, hV, hs⟩ := hs
  obtain ⟨K, q, hw⟩ := hw
  have hpos := relative_pos h hij
  have h0 (n : ℕ) : 0 ≤ μ n := (hc.error n).trans (hc.left n)
  -- near scales
  have hnear := near_tendsto hpos hu
  by_contra hcon
  -- a sequence of pairs of scales that violates the bound
  have hfr : ∃ᶠ a : ℕ in atTop, ∃ b, a + (q + 8) ≤ b ∧
      (1 + ε) * relative i j ν a < relative i j ν b := by
    have hn : ∀ᶠ a : ℕ in atTop, ∀ k < q + 8,
        relative i j ν (a + k) ≤ (1 + ε) * relative i j ν a := by
      refine (eventually_all_finset (range (q + 8))).mpr (fun k _ => ?_) |>.mono
        fun a ha k hk => ha k (mem_range.mpr hk)
      filter_upwards [(hnear k).eventually (gt_mem_nhds (by linarith : (1:ℝ) < 1 + ε))] with a ha
      exact ((div_lt_iff₀ (hpos a)).mp ha).le
    refine ((not_eventually.mp hcon).and_eventually hn).mono fun a ⟨h1, h2⟩ => ?_
    push Not at h1
    obtain ⟨b, hab, hb⟩ := h1
    refine ⟨b, ?_, hb⟩
    by_contra hlt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact absurd (h2 k (by omega)) (not_le.mpr hb)
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hfr
  choose ψ hψ hlt using hP
  have hφ' := hφ.tendsto_atTop
  have hψ' : Tendsto ψ atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_add_right _ _).trans (hψ n)) hφ'
  -- the mixed reading
  have hmix : Tendsto (fun n => cross i j ν (φ n) (ψ n) / relative i j ν (φ n)) atTop
      (𝓝 (v ^ 2)) := by
    have h1 := (hs (q + 8)).comp hφ'
    have hr : Tendsto (fun n => 3 / 2 * √(C * K * rest μ (φ n + (q + 8)))) atTop (𝓝 0) := by
      have h2 := (rest_tendsto μ).comp ((tendsto_add_atTop_nat (q + 8)).comp hφ')
      have h3 := ((h2.const_mul (C * K)).sqrt).const_mul (3 / 2 : ℝ)
      simpa using h3
    refine tendsto_of_tendsto_of_dist h1 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hr)
    filter_upwards [hφ'.eventually hw] with n hn
    have hR := hpos (φ n)
    have hS := transport hc (C := C) ht (m := φ n + (q + 2)) (l := φ n + (q + 8)) (b := ψ n)
      (U := fork i j (φ n)) ?_ (by omega) (hψ n)
    · rw [against_fork, against_fork] at hS
      have h4 : C * sixfold ν (fork i j (φ n)) (2 ^ (φ n + (q + 2) + 2)) *
          rest μ (φ n + (q + 8)) ≤
          C * K * rest μ (φ n + (q + 8)) * relative i j ν (φ n) ^ 2 := by
        have h5 : 0 ≤ rest μ (φ n + (q + 8)) := tsum_nonneg fun _ => h0 _
        have h6 := mul_le_mul_of_nonneg_left hn ‹0 ≤ C›
        calc _ ≤ C * (K * relative i j ν (φ n) ^ 2) * rest μ (φ n + (q + 8)) :=
              mul_le_mul_of_nonneg_right (by simpa [add_assoc] using h6) h5
          _ = _ := by ring
      have h7 := Real.sqrt_le_sqrt h4
      rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hR.le] at h7
      rw [Function.comp_apply, dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hR,
        div_le_iff₀ hR]
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hS
      nlinarith
    · have hU := fork_local (i := i) (j := j) (φ n)
      have hb : box (2 ^ (φ n + 2)) ⊆ box (2 ^ (φ n + (q + 2))) :=
        box_mono (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact ⟨hU.continuous, fun σ τ hστ => hU.locality σ τ (hστ.mono (by exact_mod_cast hb)),
        hU.charge⟩
  -- the limit of the positivity
  have hself : Tendsto (fun a => cross i j ν a a / relative i j ν a) atTop (𝓝 (v ^ 2)) := by
    simpa using hs 0
  have hratio : Tendsto (fun n => two i j ν (unit 0) (wave (φ n)) /
      two i j ν (unit 0) (wave (ψ n))) atTop (𝓝 1) := by
    have := (hV.comp hφ').div (hV.comp hψ') hv.ne'
    rwa [div_self hv.ne'] at this
  have hleft := (((hratio.pow 2).mul (hself.comp hψ')).const_mul (1 + ε))
  have hright := ((hratio.const_mul 2).mul hmix).sub (hself.comp hφ')
  have hle := le_of_tendsto_of_tendsto hleft hright ?_
  · have : 0 < v ^ 2 := by positivity
    nlinarith
  filter_upwards [hψ'.eventually (hV.eventually (lt_mem_nhds hv)),
    hψ'.eventually (hself.eventually (lt_mem_nhds (by positivity : 0 < v ^ 2)))] with n h1 h2
  have h3 := cross_le hp (a := φ n) h1.ne'
  have hR := hpos (φ n)
  have hS := hpos (ψ n)
  simp only [Function.comp_apply] at h2 ⊢
  set r := two i j ν (unit 0) (wave (φ n)) / two i j ν (unit 0) (wave (ψ n))
  have h4 : cross i j ν (ψ n) (ψ n) =
      cross i j ν (ψ n) (ψ n) / relative i j ν (ψ n) * relative i j ν (ψ n) :=
    (div_mul_cancel₀ _ hS.ne').symm
  set x := cross i j ν (ψ n) (ψ n) / relative i j ν (ψ n)
  have h5 : (1 + ε) * (r ^ 2 * x) * relative i j ν (φ n) ≤ r ^ 2 * cross i j ν (ψ n) (ψ n) := by
    rw [h4]
    have := mul_le_mul_of_nonneg_left (hlt n).le (mul_nonneg (sq_nonneg r) h2.le)
    linarith
  have h6 : (2 * r * (cross i j ν (φ n) (ψ n) / relative i j ν (φ n)) -
      cross i j ν (φ n) (φ n) / relative i j ν (φ n)) * relative i j ν (φ n) =
      2 * r * cross i j ν (φ n) (ψ n) - cross i j ν (φ n) (φ n) := by
    field_simp
  refine le_of_mul_le_mul_right ?_ hR
  rw [h6]
  exact h5.trans h3

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end

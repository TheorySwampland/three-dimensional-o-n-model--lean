module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Sided
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Late
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Newton

/-! The ordinary two-point function of a source near the origin and an interval of
scales, non-gaussianity/reconnect/flux.md, (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open Finset MeasureTheory
open Duration (Window window two)
open Radial (rad)
open Ratio (IsSource IsCost IsLocal Transfer against echo sixfold wave window_local window_rotate
  continuous_window transport_interval two_sum)
open Fourth (reflect)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {μ e : ℕ → ℝ} {p : Window}

theorem source_local {r : ℕ} (hp : p.support ⊆ box r) :
    IsLocal i j (window (N := N) i j p) r where
  continuous := continuous_window i j p
  locality _ _ h := window_local p (by exact_mod_cast hp) h
  charge h s σ := window_rotate h s p σ

theorem against_source (p w : Window) :
    against i j ν (window i j p) w = two i j ν p w := by
  rw [Ratio.two_eq, Ratio.second, Ratio.re_integral (Ratio.continuous_second i j p w), against]

theorem charge_le (h : Threshold.BoundaryState β ν) (i j : Fin N) {t : ℕ} (ht : 1 ≤ t)
    {x : Site} (hx : t ≤ rad x) : charge i j 1 ν x ≤ 750 / t := by
  have hb := Energy.base h i j
  refine (le_abs_self _).trans ((hb.dominated (Nat.zero_le _)).trans ?_)
  refine (hb.axis_antitone (Nat.zero_le _) hx).trans ((Energy.infrared h i j ht).trans ?_)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact div_le_self (by norm_num) (by exact_mod_cast N.pos)

/-- The reflected squares of a source in units of the distance. -/
theorem sixfold_source (h : Threshold.BoundaryState β ν) (i j : Fin N) {r t : ℕ}
    (hp : IsSource p r) (hr : 2 * r ≤ t) (ht : 1 ≤ t) : sixfold ν (window i j p) t ≤ 4500 := by
  have he (k : Fin 3) (m : ℤ) (hm : m = 2 * t ∨ m = -(2 * t)) :
      echo ν (window i j p) (.axis k) m ≤ 750 / t := by
    have h0 : echo ν (window i j p) (.axis k) m = two i j ν p (reflect (.axis k) m p) := by
      rw [Ratio.two_eq, Ratio.second, Ratio.re_integral (Ratio.continuous_second i j p _), echo]
      simp only [window_field, Fourth.field_reflect]
    rw [h0, two_sum h.stationary]
    calc _ ≤ ∑ x ∈ p.support, ∑ y ∈ (reflect (.axis k) m p).support,
          p x * reflect (.axis k) m p y * (750 / t) := by
          refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
          have hy0 : (0:ℝ) ≤ reflect (.axis k) m p y := by
            rw [Fourth.reflect_apply]
            exact hp.nonneg _
          refine mul_le_mul_of_nonneg_left (charge_le h i j ht ?_) (mul_nonneg (hp.nonneg x) hy0)
          have h1 := Radial.natAbs_le_rad x k
          have h2 := Radial.mem_box_iff.mp (hp.support hx)
          rw [Finsupp.mem_support_iff, Fourth.reflect_apply] at hy
          have h3 := Radial.mem_box_iff.mp (hp.support (Finsupp.mem_support_iff.mpr hy))
          have h4 := Radial.natAbs_le_rad ((Normal.axis k).mirror m y) k
          have h5 : (Normal.axis k).mirror m y k = m - y k := by
            rw [Normal.axis_mirror]
            simp [QFTInfra.LatticeMaximalCorrelation.axisReflection]
          have h6 := Radial.natAbs_le_rad (y - x) k
          rw [h5] at h4
          rw [Pi.sub_apply] at h6
          omega
      _ = (p.sum fun _ a => a) * ((reflect (.axis k) m p).sum fun _ a => a) * (750 / t) := by
          rw [Finsupp.sum, Finsupp.sum, sum_mul_sum, sum_mul]
          exact sum_congr rfl fun x _ => by rw [sum_mul]
      _ = _ := by
          rw [reflect, Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl, hp.total,
            one_mul, one_mul]
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  rw [sixfold]
  calc _ ≤ (t:ℝ) * ∑ _k : Fin 3, ((750:ℝ) / t + 750 / t) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) ht0.le
        exact add_le_add (he k _ (.inl rfl)) (he k _ (.inr rfl))
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        norm_num

/-- A source near the origin against one Laplace window. -/
theorem exists_wave_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : Window) (b : ℕ), IsSource p (2 ^ b / 1000) →
      |two i j ν p (wave b)| ≤ K := by
  obtain ⟨K, hK, hw⟩ := Ratio.Far.wave_mass
  refine ⟨3000 * K, by positivity, fun p b hp => ?_⟩
  have hv {x y : Site} (hx : x ∈ p.support) (hy : y ∈ (wave b).support) :
      |charge i j 1 ν (y - x)| ≤ 3000 / 2 ^ b := by
    have hc : 0 ≤ charge i j 1 ν (y - x) := by
      rw [Growth.charge_one h.stationary h.isotropic]
      exact mul_nonneg (by positivity) (h.point _).1
    rcases lt_or_ge b 4 with hb | hb
    · refine (Growth.abs_charge_le_one hij h.stationary 1 _).trans ?_
      rw [le_div_iff₀ (by positivity), one_mul]
      calc (2:ℝ) ^ b ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hb.le
        _ ≤ _ := by norm_num
    · obtain ⟨h1, _⟩ := Ratio.Far.wave_range hb (hp.support hx) (Finsupp.mem_support_iff.mp hy)
      have h2 : 2 ^ (b - 2) ≤ rad (y - x) := by
        have : 2 ^ b = 4 * 2 ^ (b - 2) := by
          rw [show (4:ℕ) = 2 ^ 2 from rfl, ← pow_add]
          congr 1
          omega
        omega
      rw [abs_of_nonneg hc]
      refine (charge_le h i j Nat.one_le_two_pow h2).trans_eq ?_
      have : (2:ℝ) ^ b = 4 * 2 ^ (b - 2) := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_add]
        congr 1
        omega
      push_cast
      rw [this]
      field_simp
      norm_num
  rw [two_sum h.stationary]
  calc _ ≤ ∑ x ∈ p.support, p x * (3000 / 2 ^ b * (K * 2 ^ b)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
        calc _ ≤ ∑ y ∈ (wave b).support, p x * (3000 / 2 ^ b * |wave b y|) := by
              refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
              rw [abs_mul, abs_mul, abs_of_nonneg (hp.nonneg x), mul_assoc, mul_comm |wave b y|]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hv hx hy)
                (abs_nonneg _)) (hp.nonneg x)
          _ = p x * (3000 / 2 ^ b * ∑ y ∈ (wave b).support, |wave b y|) := by
              rw [mul_sum, mul_sum]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (le_trans ?_ (hw b)) (by positivity)) (hp.nonneg x)
              exact sum_le_sum_of_subset_of_nonneg (Ratio.Far.wave_support b)
                fun _ _ _ => abs_nonneg _
    _ = _ := by
        have := hp.total
        rw [Finsupp.sum] at this
        rw [← sum_mul, this]
        field_simp

/-- The two-point function of a source against an interval of scales is paid by the costs
of the interval. -/
theorem flux_interval (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hc : IsCost i j ν μ e)
    (ht : Transfer i j ν e) {c : ℝ} (hc0 : 0 < c) (hμ : ∀ l < 9, c ≤ μ l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Window) (a b : ℕ), IsSource p (2 ^ a / 1000) → a ≤ b →
      two i j ν p (wave b - wave a) ^ 2 ≤ C * ∑ l ∈ Ico a b, μ l := by
  obtain ⟨Ct, hCt, ht⟩ := ht
  obtain ⟨K, hK, hw⟩ := exists_wave_bound h hij
  refine ⟨4 * K ^ 2 / c + 9 * (Ct * 4500), by positivity, fun p a b hp hab => ?_⟩
  have h0 (n : ℕ) : 0 ≤ μ n := (hc.error n).trans (hc.left n)
  have hS : 0 ≤ ∑ l ∈ Ico a b, μ l := sum_nonneg fun n _ => h0 n
  have he : two i j ν p (wave b - wave a) = two i j ν p (wave b) - two i j ν p (wave a) := by
    rw [sub_eq_add_neg, Ratio.two_add, ← neg_one_smul ℝ (wave a), Ratio.two_smul_right]
    ring
  rcases hab.eq_or_lt with rfl | hlt
  · rw [he]
    simp
  rcases lt_or_ge a 9 with ha | ha
  · have h1 : c ≤ ∑ l ∈ Ico a b, μ l :=
      (hμ a ha).trans (single_le_sum (f := μ) (fun n _ => h0 n) (mem_Ico.mpr ⟨le_rfl, hlt⟩))
    have h2 := hw p a hp
    have h3 := hw p b (hp.mono (Nat.div_le_div_right (Nat.pow_le_pow_right two_pos hab)))
    have h4 : two i j ν p (wave b - wave a) ^ 2 ≤ 4 * K ^ 2 := by
      rw [he, ← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add h3 h2)) 2).trans_eq ?_
      ring
    calc _ ≤ 4 * K ^ 2 := h4
      _ = 4 * K ^ 2 / c * c := by field_simp
      _ ≤ (4 * K ^ 2 / c + 9 * (Ct * 4500)) * ∑ l ∈ Ico a b, μ l :=
          mul_le_mul (le_add_of_nonneg_right (by positivity)) h1 hc0.le (by positivity)
  · have hr : 2 ^ a / 1000 ≤ 2 ^ (a - 9) := by
      have : 2 ^ a = 512 * 2 ^ (a - 9) := by
        rw [show (512:ℕ) = 2 ^ 9 from rfl, ← pow_add]
        congr 1
        omega
      omega
    have h1 := transport_interval hc ht (source_local (i := i) (j := j)
      (hp.support.trans (Ratio.box_mono hr))) (m := a - 9) (l := a) (by omega) hab
    rw [against_source, against_source, ← he] at h1
    have h2 := sixfold_source (t := 2 ^ (a - 9 + 2)) h i j hp
      (by rw [pow_add]; omega) Nat.one_le_two_pow
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_
    have h3 : √(Ct * sixfold ν (window i j p) (2 ^ (a - 9 + 2)) * ∑ l ∈ Ico a b, μ l) ^ 2 ≤
        Ct * 4500 * ∑ l ∈ Ico a b, μ l := by
      refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCt) hS)) 2).trans_eq ?_
      exact Real.sq_sqrt (by positivity)
    rw [mul_pow]
    have h4 : 0 ≤ 4 * K ^ 2 / c * ∑ l ∈ Ico a b, μ l := by positivity
    nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end

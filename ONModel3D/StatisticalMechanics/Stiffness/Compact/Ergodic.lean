module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Average
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Exterior

/-! A bounded array with small averages over a fixed set of displacements does not
correlate with a rough array in spatial averages, continuity/macro-potential.md (4).  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m m' : ℕ → ℝ} {M R : ℕ} {f : RealTest}
  {Y : Site → Ω → ℝ} {c : LatticeBond → Ω → ℝ}

/-- A bounded array whose averages over a suitable finite set of displacements
are small in mean, uniformly in the site. -/
structure MeanErgodic (μ : Measure Ω) (Y : Site → Ω → ℝ) : Prop where
  measurable : ∀ x, AEStronglyMeasurable (Y x) μ
  bound : ∀ x ω, |Y x ω| ≤ 2
  average : ∀ η : ℝ, 0 < η → ∃ K : Finset Site, K.Nonempty ∧
    ∀ x, ∫ ω, |(∑ k ∈ K, Y (x + k) ω) / K.card| ∂μ ≤ η

/-- The sum over a box may be displaced inside a larger box. -/
theorem sum_box_shift {r : ℕ} (hr : r ≤ R) {k : Site} (hk : k ∈ box r) {F : Site → ℝ}
    (hF : ∀ x, x ∉ box (M * R) → F x = 0) :
    ∑ x ∈ box ((M + 1) * R), F (x + k) = ∑ x ∈ box (M * R), F x := by
  have h : ∑ x ∈ box ((M + 1) * R), F (x + k) =
      ∑ y ∈ (box ((M + 1) * R)).map (addRightEmbedding k), F y := by
    rw [Finset.sum_map]
    rfl
  rw [h]
  refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => hF y hy).symm
  refine Finset.mem_map.mpr ⟨y - k, ?_, sub_add_cancel y k⟩
  rw [Pressure.box_mem_iff] at hk hy ⊢
  intro i
  have h1 := hk i
  have h2 := hy i
  rw [add_mul, one_mul, Pi.sub_apply]
  push_cast at h1 h2 ⊢
  have : (r:ℤ) ≤ R := by exact_mod_cast hr
  constructor <;> linarith

/-- The pointwise comparison with the averages over the displacements. -/
theorem replace_pointwise {r : ℕ} (hr : r ≤ R) {K : Finset Site} (hK : K.Nonempty)
    (hKr : K ⊆ box r) {g y u : Site → ℝ} {B δ : ℝ} (hg : ∀ x, |g x| ≤ B)
    (h0 : ∀ x, x ∉ box (M * R) → g x = 0) (hδ : ∀ k ∈ K, ∀ x, |g (x + k) - g x| ≤ δ)
    (hy : ∀ x, |y x| ≤ 2) :
    |∑ x ∈ box (M * R), g x * (y x * u x)| ≤
      (∑ k ∈ K, ∑ x ∈ box ((M + 1) * R),
        (2 * δ * |u (x + k)| + 2 * B * |u (x + k) - u x|)) / K.card +
        ∑ x ∈ box ((M + 1) * R), B * |u x * ((∑ k ∈ K, y (x + k)) / K.card)| := by
  have hc : (0:ℝ) < K.card := by exact_mod_cast hK.card_pos
  let Q := box ((M + 1) * R)
  have e : (K.card : ℝ) * ∑ x ∈ box (M * R), g x * (y x * u x) =
      ∑ k ∈ K, ∑ x ∈ Q, (g (x + k) * u (x + k) - g x * u x) * y (x + k) +
        K.card * ∑ x ∈ Q, g x * (u x * ((∑ k ∈ K, y (x + k)) / K.card)) := by
    have h1 : ∑ k ∈ K, ∑ x ∈ Q, g (x + k) * (y (x + k) * u (x + k)) =
        K.card * ∑ x ∈ box (M * R), g x * (y x * u x) := by
      rw [Finset.sum_congr rfl fun k hk => sum_box_shift (F := fun x => g x * (y x * u x)) hr
        (hKr hk) fun x hx => by rw [h0 x hx, zero_mul], Finset.sum_const, nsmul_eq_mul]
    have h2 : (K.card : ℝ) * ∑ x ∈ Q, g x * (u x * ((∑ k ∈ K, y (x + k)) / K.card)) =
        ∑ k ∈ K, ∑ x ∈ Q, g x * u x * y (x + k) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      field_simp
    rw [← h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hB : 0 ≤ B := (abs_nonneg _).trans (hg 0)
  have h1 (k : Site) (hk : k ∈ K) (x : Site) :
      |(g (x + k) * u (x + k) - g x * u x) * y (x + k)| ≤
        2 * δ * |u (x + k)| + 2 * B * |u (x + k) - u x| := by
    have h2 : |g (x + k) * u (x + k) - g x * u x| ≤ δ * |u (x + k)| + B * |u (x + k) - u x| := by
      have : g (x + k) * u (x + k) - g x * u x =
          (g (x + k) - g x) * u (x + k) + g x * (u (x + k) - u x) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hδ k hk x) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hg x) (abs_nonneg _))
    rw [abs_mul]
    calc _ ≤ (δ * |u (x + k)| + B * |u (x + k) - u x|) * 2 :=
          mul_le_mul h2 (hy _) (abs_nonneg _) ((abs_nonneg _).trans h2)
      _ = _ := by ring
  have h3 : |(K.card : ℝ) * ∑ x ∈ box (M * R), g x * (y x * u x)| ≤
      ∑ k ∈ K, ∑ x ∈ Q, (2 * δ * |u (x + k)| + 2 * B * |u (x + k) - u x|) +
        K.card * ∑ x ∈ Q, B * |u x * ((∑ k ∈ K, y (x + k)) / K.card)| := by
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => h1 k hk x))
    · rw [abs_mul, abs_of_pos hc]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun x _ => ?_)) hc.le
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hg x) (abs_nonneg _)
  rw [abs_mul, abs_of_pos hc] at h3
  rw [← mul_le_mul_iff_right₀ hc]
  refine h3.trans (le_of_eq ?_)
  rw [mul_add, mul_div_cancel₀ _ hc.ne']

variable [IsProbabilityMeasure μ]

theorem exists_replace_small (hY : MeanErgodic μ Y) (hc : Elliptic μ m' c) (m : ℕ → ℝ) (C : ℝ)
    (hf : Within M f) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℕ in atTop, ∀ U : Site → Ω → ℝ, Rough μ m C R U c →
      ∫ ω, |average M R f fun x => Y x ω * U x ω| ∂μ ≤ η := by
  obtain ⟨B, hB, hfB⟩ := exists_sample_le f
  let a : ℝ := (2 * ((M + 1 : ℕ) : ℝ) + 1) ^ 3
  have ha : 0 < a := by positivity
  let T := B * a * √(m 2)
  have hT : 0 ≤ T := by positivity
  obtain ⟨K, hK, hKY⟩ := hY.average ((η / (3 * (T + 1))) ^ 2 / 2) (by positivity)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, K ⊆ box r := by
    obtain ⟨l, hl⟩ := Geometry.finite_box K.finite_toSet 0
    refine ⟨l, fun k hk => (Pressure.box_mem_iff _ _).mpr fun i => ?_⟩
    have := Geometry.mem_move_box.mp (hl hk) i
    rw [Pi.zero_apply, sub_zero] at this
    exact abs_le.mp this
  let ω₁ := η / (6 * (a * |m 1| + 1))
  let δ := η / (6 * (B + 1))
  have hω : 0 < ω₁ := by positivity
  have hδ : 0 < δ := by positivity
  have h1 : ∀ᶠ R : ℕ in atTop, ∀ k ∈ K, ∀ x, |sample R f (x + k) - sample R f x| ≤ ω₁ :=
    (Filter.eventually_all_finset K).mpr fun k _ => eventually_sample_shift f k hω
  have h2 : ∀ᶠ R : ℕ in atTop, ∀ k ∈ K, ∀ U : Site → Ω → ℝ, Rough μ m C R U c →
      ∀ Q : Finset Site, (Q.card : ℝ) ≤ a * R ^ 3 →
        ∑ x ∈ Q, ∫ ω, |U (x + k) ω - U x ω| ∂μ ≤ δ * R ^ 3 :=
    (Filter.eventually_all_finset K).mpr fun k _ => exists_shift_small hc m C a ha.le k hδ
  filter_upwards [h1, h2, eventually_ge_atTop r, eventually_ge_atTop 1] with R h1 h2 hrR hR U hU
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hc0 : (0:ℝ) < K.card := by exact_mod_cast hK.card_pos
  let Q := box ((M + 1) * R)
  have hQ : (Q.card : ℝ) ≤ a * R ^ 3 := box_card_le (M + 1) hR
  let Z (x : Site) (ω : Ω) : ℝ := (∑ k ∈ K, Y (x + k) ω) / K.card
  have hZm (x : Site) : AEStronglyMeasurable (Z x) μ := by
    have h : AEStronglyMeasurable (fun ω => ∑ k ∈ K, Y (x + k) ω) μ :=
      Finset.aestronglyMeasurable_fun_sum K fun k _ => hY.measurable _
    simpa only [Z, div_eq_mul_inv] using h.mul_const _
  have hZ2 (x : Site) (ω : Ω) : |Z x ω| ≤ 2 := by
    rw [abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ _ fun k _ => hY.bound _ _).trans_eq
      ((nsmul_eq_mul _ _).trans (mul_comm _ _))
  have hZ (x : Site) : Moderate μ (fun q => 2 ^ q) (Z x) :=
    Moderate.of_bound (hZm x) (.of_forall (hZ2 x))
  have hZs (x : Site) : ∫ ω, |U x ω * Z x ω| ∂μ ≤ √(m 2) * (η / (3 * (T + 1))) := by
    refine (integral_mul_le (hU.field x).memLp_two (hZ x).memLp_two).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt (hU.field x).integral_sq) ?_ (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    calc ∫ ω, Z x ω ^ 2 ∂μ ≤ ∫ ω, 2 * |Z x ω| ∂μ := by
          refine integral_mono (hZ x).memLp_two.integrable_sq
            ((hZ x).integrable_one.abs.const_mul 2) fun ω => ?_
          change Z x ω ^ 2 ≤ 2 * |Z x ω|
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right (hZ2 x ω) (abs_nonneg _)
      _ = 2 * ∫ ω, |Z x ω| ∂μ := integral_const_mul _ _
      _ ≤ 2 * ((η / (3 * (T + 1))) ^ 2 / 2) := mul_le_mul_of_nonneg_left (hKY x) (by norm_num)
      _ = _ := by ring
  have i1 (x k : Site) : Integrable (fun ω => 2 * ω₁ * |U (x + k) ω| +
      2 * B * |U (x + k) ω - U x ω|) μ :=
    ((hU.field _).integrable_one.abs.const_mul _).add
      (((hU.field _).sub (hU.field _)).integrable_one.abs.const_mul _)
  have i2 (x : Site) : Integrable (fun ω => B * |U x ω * Z x ω|) μ :=
    ((hU.field x).mul (hZ x)).integrable_one.abs.const_mul B
  have i3 : Integrable (fun ω => (∑ k ∈ K, ∑ x ∈ Q, (2 * ω₁ * |U (x + k) ω| +
      2 * B * |U (x + k) ω - U x ω|)) / K.card) μ :=
    (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun x _ => i1 x k).div_const _
  have i4 : Integrable (fun ω => ∑ x ∈ Q, B * |U x ω * Z x ω|) μ :=
    integrable_finsetSum _ fun x _ => i2 x
  have key : ∫ ω, |average M R f fun x => Y x ω * U x ω| ∂μ ≤
      ((∑ k ∈ K, ∑ x ∈ Q, (2 * ω₁ * ∫ ω, |U (x + k) ω| ∂μ +
        2 * B * ∫ ω, |U (x + k) ω - U x ω| ∂μ)) / K.card +
          ∑ x ∈ Q, B * ∫ ω, |U x ω * Z x ω| ∂μ) / R ^ 3 := by
    have e : ((∑ k ∈ K, ∑ x ∈ Q, (2 * ω₁ * ∫ ω, |U (x + k) ω| ∂μ +
        2 * B * ∫ ω, |U (x + k) ω - U x ω| ∂μ)) / K.card +
          ∑ x ∈ Q, B * ∫ ω, |U x ω * Z x ω| ∂μ) / R ^ 3 =
        ∫ ω, ((∑ k ∈ K, ∑ x ∈ Q, (2 * ω₁ * |U (x + k) ω| +
          2 * B * |U (x + k) ω - U x ω|)) / K.card + ∑ x ∈ Q, B * |U x ω * Z x ω|) / R ^ 3 ∂μ := by
      rw [integral_div, integral_add i3 i4, integral_div, integral_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun x _ => i1 x k, integral_finsetSum _ fun x _ => i2 x]
      congr 2
      · congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun x _ => i1 x k]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [integral_add ((hU.field _).integrable_one.abs.const_mul _)
          (((hU.field _).sub (hU.field _)).integrable_one.abs.const_mul _),
          integral_const_mul, integral_const_mul]
      · exact Finset.sum_congr rfl fun x _ => (integral_const_mul _ _).symm
    rw [e]
    refine integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _) ((i3.add i4).div_const _)
      (.of_forall fun ω => ?_)
    change |(∑ x ∈ box (M * R), sample R f x * (Y x ω * U x ω)) / R ^ 3| ≤ _
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < R ^ 3)]
    exact div_le_div_of_nonneg_right (replace_pointwise hrR hK hr (hfB R)
      (fun x hx => sample_zero hf hR hx) h1 (hY.bound · ω)) (by positivity)
  refine key.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have m1 : ∀ x, ∫ ω, |U x ω| ∂μ ≤ |m 1| := fun x => by
    have := (hU.field x).le 1
    simp only [pow_one] at this
    exact this.trans (le_abs_self _)
  have b1 (k : Site) (hk : k ∈ K) : ∑ x ∈ Q, (2 * ω₁ * ∫ ω, |U (x + k) ω| ∂μ +
      2 * B * ∫ ω, |U (x + k) ω - U x ω| ∂μ) ≤ 2 / 3 * η * R ^ 3 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have c1 : ∑ x ∈ Q, ∫ ω, |U (x + k) ω| ∂μ ≤ a * R ^ 3 * |m 1| :=
      ((Finset.sum_le_card_nsmul _ _ _ fun x _ => m1 (x + k)).trans_eq (nsmul_eq_mul _ _)).trans
        (mul_le_mul_of_nonneg_right hQ (abs_nonneg _))
    have c2 := h2 k hk U hU Q hQ
    have c3 : 2 * ω₁ * (a * R ^ 3 * |m 1|) ≤ 1 / 3 * η * R ^ 3 := by
      calc 2 * ω₁ * (a * R ^ 3 * |m 1|) ≤ 2 * ω₁ * (a * |m 1| + 1) * R ^ 3 := by
            have : 0 ≤ 2 * ω₁ * R ^ 3 := by positivity
            nlinarith
        _ = _ := by
          change 2 * (η / (6 * (a * |m 1| + 1))) * (a * |m 1| + 1) * R ^ 3 = _
          field_simp
          norm_num
    have c4 : 2 * B * (δ * R ^ 3) ≤ 1 / 3 * η * R ^ 3 := by
      calc 2 * B * (δ * R ^ 3) ≤ 2 * (B + 1) * (δ * R ^ 3) := by gcongr; linarith
        _ = _ := by
          change 2 * (B + 1) * (η / (6 * (B + 1)) * R ^ 3) = _
          field_simp
          norm_num
    have c5 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 2 * ω₁)
    have c6 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 2 * B)
    linarith
  have b2 : (∑ k ∈ K, ∑ x ∈ Q, (2 * ω₁ * ∫ ω, |U (x + k) ω| ∂μ +
      2 * B * ∫ ω, |U (x + k) ω - U x ω| ∂μ)) / K.card ≤ 2 / 3 * η * R ^ 3 := by
    rw [div_le_iff₀ hc0]
    exact (Finset.sum_le_card_nsmul _ _ _ b1).trans_eq ((nsmul_eq_mul _ _).trans (mul_comm _ _))
  have b3 : ∑ x ∈ Q, B * ∫ ω, |U x ω * Z x ω| ∂μ ≤ 1 / 3 * η * R ^ 3 := by
    rw [← Finset.mul_sum]
    have c1 : ∑ x ∈ Q, ∫ ω, |U x ω * Z x ω| ∂μ ≤ a * R ^ 3 * (√(m 2) * (η / (3 * (T + 1)))) :=
      ((Finset.sum_le_card_nsmul _ _ _ fun x _ => hZs x).trans_eq (nsmul_eq_mul _ _)).trans
        (mul_le_mul_of_nonneg_right hQ (by positivity))
    calc B * ∑ x ∈ Q, ∫ ω, |U x ω * Z x ω| ∂μ ≤
        B * (a * R ^ 3 * (√(m 2) * (η / (3 * (T + 1))))) := by gcongr
      _ = T * (η / (3 * (T + 1)) * R ^ 3) := by
        change _ = B * a * √(m 2) * _
        ring
      _ ≤ (T + 1) * (η / (3 * (T + 1)) * R ^ 3) := by gcongr; linarith
      _ = _ := by field_simp
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end

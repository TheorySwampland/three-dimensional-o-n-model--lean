module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Total

/-! The time of the first arm at one scale, summable/duration.md (1). The constants
depend only on the number of arms and on the bounds collected in `Frame`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {N : ℕ+} {i j m : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Window}
  {k l B : ℕ} {r b g C K : ℝ} {I V Q : Finset Site}

/-- The correlation inequalities used at every scale. -/
structure Inequalities (i j m : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  positive : Positive i j ν
  exchange : RootExchange i j ν
  group : GroupExtraction i j ν
  interlacing : RootInterlacing i j ν
  row : RowBound i j ν
  cut : CutBound i j m ν

/-- The bounds at the scale `r`: `b` and `g` are the two axial amplitudes, `I` is the inner
shell, `V` a box of translations and `Q` a box containing `I + V`. -/
structure Frame (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (B : ℕ)
    (C K r b g : ℝ) (I V Q : Finset Site) : Prop where
  scale : 1 ≤ r
  const : 1 ≤ K
  cost : 0 ≤ C
  double_pos : 0 < b
  axial_pos : 0 < g
  double_le : b ≤ √2 * g
  lower : 1 ≤ K * (r * g)
  inner : ∀ y ∈ I, r * two i j ν (unit 0) (unit y) ≤ C
  shift : ∀ x ∈ I, ∀ w ∈ V, x + w ∈ Q
  card_shell : (I.card : ℝ) ≤ K * r ^ 3
  card_shift : r ^ 3 ≤ (V.card : ℝ)
  card_box : (Q.card : ℝ) ≤ K * r ^ 3
  single : ∀ l : ℕ, 1 ≤ l → ∫ σ, ‖∑ x ∈ Q, coord i j (σ x)‖ ^ (2 * l) ∂ν.toMeasure ≤
    (K * l ^ B * (r ^ 2 * √r)) ^ (2 * l)
  double : ∀ l : ℕ, 1 ≤ l → ∫ σ, ‖∑ x ∈ Q, coord i j (σ x) ^ 2‖ ^ (2 * l) ∂ν.toMeasure ≤
    (K * l ^ B * (r ^ 3 * b)) ^ (2 * l)

/-- The constant of (1). -/
def cost (k : ℕ) (C K : ℝ) : ℝ :=
  2 ^ (2 * k) * (k.factorial * (k * (k * k * C + 1) ^ (k - 1))) * (4 * C + 1) ^ k * (K + k)

theorem one_le_cost (hk : 1 ≤ k) (hC : 0 ≤ C) (hK : 1 ≤ K) : 1 ≤ cost k C K := by
  have h1 : (1 : ℝ) ≤ 2 ^ (2 * k) := one_le_pow₀ one_le_two
  have h2 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
  have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h4 : (1 : ℝ) ≤ (k * k * C + 1) ^ (k - 1) :=
    one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have h5 : (1 : ℝ) ≤ (4 * C + 1) ^ k := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have h6 : 1 ≤ K + k := by linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h2
      (one_le_mul_of_one_le_of_one_le h3 h4))) h5) h6

private theorem legs_cost (hf : Frame i j ν B C K r b g I V Q) (hl : 1 ≤ l)
    (S T : Finset (Leg l)) (n : ℕ) (hn : n ≤ k) (hS : S.card + n = 2 * l)
    (hT : T.card + n = 2 * l) :
    r⁻¹ ^ n * ∏ a, (fun e : ℕ => if e = 0 then K * r ^ 3 else if e = 1 then
        K * l ^ B * (r ^ 2 * √r) else K * l ^ B * (r ^ 3 * b)) (degree S T a) ≤
      (K ^ 2 * l ^ B * (r ^ 3 * b)) ^ (2 * l) * (b / (√2 * g))⁻¹ ^ (2 * k) := by
  have hr : 0 < r := one_pos.trans_le hf.scale
  have hK := hf.const
  have hK0 : 0 < K := one_pos.trans_le hK
  have hb := hf.double_pos
  have hg := hf.axial_pos
  have hL : (1 : ℝ) ≤ (l : ℝ) ^ B := one_le_pow₀ (by exact_mod_cast hl)
  have hs2 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; exact one_le_two
  have hsr : 0 < √r := Real.sqrt_pos.mpr hr
  have hrr : √r ^ 2 = r := Real.sq_sqrt hr.le
  have hbase : K * l ^ B * r ^ 2 ≤ K ^ 2 * l ^ B * (r ^ 3 * b) * (b / (√2 * g))⁻¹ := by
    have he : K ^ 2 * l ^ B * (r ^ 3 * b) * (b / (√2 * g))⁻¹ =
        K * l ^ B * r ^ 2 * (K * (r * g) * √2) := by
      field_simp
    rw [he]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hf.lower hs2)
  have h := prod_degree_le (k := k) hS hT hn (X := fun e : ℕ => if e = 0 then K * r ^ 3 else
      if e = 1 then K * l ^ B * (r ^ 2 * √r) else K * l ^ B * (r ^ 3 * b)) (s := (√r)⁻¹)
    (c := b / (√2 * g)) (G := K ^ 2 * l ^ B * (r ^ 3 * b)) (by positivity) (by positivity)
    ((div_le_one (by positivity)).mpr hf.double_le) (by positivity)
    (fun e _ => by split_ifs <;> positivity) ?_ ?_ ?_
  · rwa [pow_mul, inv_pow, hrr] at h
  · simp only [OfNat.ofNat_ne_zero, ite_false, OfNat.ofNat_ne_one]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    nlinarith
  · simp only [one_ne_zero, ite_false, ite_true]
    refine le_trans (le_of_eq ?_) hbase
    field_simp
  · simp only [ite_true]
    refine le_trans ?_ hbase
    rw [inv_pow, hrr]
    calc
      r⁻¹ * (K * r ^ 3) = K * 1 * r ^ 2 := by field_simp
      _ ≤ _ := by gcongr

/-- Equation (1) at one scale. -/
theorem time_moment (hq : Inequalities i j m ν) (ht : IsTranslationInvariant ν)
    (hf : Frame i j ν B C K r b g I V Q) (hW : 0 ≤ W) (h1 : two i j ν (unit 0) W = 1)
    (hO : ∀ x ∈ I, two i j ν (unit x) W ≤ C) (hk : 2 ≤ k) (hl : 1 ≤ l)
    (hA : 0 < arm i j ν W k) (hB : 0 < arm i j ν W (k - 1)) :
    ((∑ x ∈ I, stay i j m ν W k x) / (r ^ 3 * b)) ^ (2 * l) ≤
      (16 * cost k C K * K ^ 2 * l ^ (2 * k + B + 1)) ^ (2 * l) *
        ((1 + (∑ x ∈ I, visit i j ν W k x) / r ^ 2) *
          ((b / (√2 * g))⁻¹ ^ (2 * k) * (arm i j ν W (k - 1))⁻¹ ^ (k - 1))) := by
  have hr : 0 < r := one_pos.trans_le hf.scale
  have hK0 : 0 < K := one_pos.trans_le hf.const
  have hb := hf.double_pos
  have hg := hf.axial_pos
  have hC := hf.cost
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set A := arm i j ν W k
  set A' := arm i j ν W (k - 1)
  set Λ := (∑ x ∈ I, visit i j ν W k x) / r ^ 2
  set Ξ := (K ^ 2 * l ^ B * (r ^ 3 * b)) ^ (2 * l) * (b / (√2 * g))⁻¹ ^ (2 * k)
  have hΞ : 0 ≤ Ξ := by positivity
  have hvis (y : Site) : 0 ≤ visit i j ν W k y := by
    refine div_nonneg (hq.positive _ _
      (fun v hv => (Multiset.eq_of_mem_replicate hv) ▸ unit_nonneg 0) fun v hv => ?_)
      (mul_nonneg (Nat.cast_nonneg _) hA.le)
    rcases Multiset.mem_add.mp hv with hv | hv
    · exact (Multiset.eq_of_mem_replicate hv) ▸ unit_nonneg y
    · exact (Multiset.eq_of_mem_replicate hv) ▸ hW
  have hΛ : 0 ≤ Λ := div_nonneg (Finset.sum_nonneg fun y _ => hvis y) (by positivity)
  have hm := moment_le hq.positive hq.exchange hq.interlacing hq.row hq.group ht hW h1 hk hl hr hC
    hf.inner hO hA hB hf.shift
    (X := fun e : ℕ => if e = 0 then K * r ^ 3 else if e = 1 then
        K * l ^ B * (r ^ 2 * √r) else K * l ^ B * (r ^ 3 * b))
    (fun e _ => by
      have : 0 < √r := Real.sqrt_pos.mpr hr
      split_ifs <;> positivity)
    (fun e he => by
      interval_cases e
      · simp only [pow_zero, ite_true, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast,
          integral_const, probReal_univ, one_smul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hf.card_box _
      · simpa using hf.single l hl
      · simpa using hf.double l hl)
    hΞ (fun S T n hn hS hT => legs_cost hf hl S T n hn hS hT)
  have hM0 : 0 ≤ moment i j ν W k l I := by
    rw [moment_eq]
    refine Finset.sum_nonneg fun p _ => hq.positive _ _ (fun v hv => ?_) fun v hv => ?_ <;>
      rcases Multiset.mem_add.mp hv with hv | hv
    · exact (Multiset.eq_of_mem_replicate hv) ▸ unit_nonneg 0
    · obtain ⟨s, _, rfl⟩ := Multiset.mem_map.mp hv; exact unit_nonneg _
    · exact (Multiset.eq_of_mem_replicate hv) ▸ hW
    · obtain ⟨s, _, rfl⟩ := Multiset.mem_map.mp hv; exact unit_nonneg _
  have hrate : (I.card + k * ∑ y ∈ I, r * visit i j ν W k y) ≤ r ^ 3 * ((K + k) * (1 + Λ)) := by
    have he : ∑ y ∈ I, r * visit i j ν W k y = r ^ 3 * Λ := by
      rw [← Finset.mul_sum]
      simp only [Λ]
      field_simp
    rw [he]
    have h2 := hf.card_shell
    have h3 : 0 ≤ r ^ 3 * (K * Λ + k) := by positivity
    nlinarith
  set Z := (K + k) * (1 + Λ)
  have hZ : 0 ≤ Z := by positivity
  have hH : 0 ≤ headCost i j ν W k C := by unfold headCost; positivity
  have hmom : moment i j ν W k l I ≤ 2 ^ (k + 2 * l) * (2 ^ (k + 2 * l) *
      (headCost i j ν W k C * ((2 * l : ℝ) ^ 2 * C + 1) ^ k * (2 ^ (2 * l) * (Z * Ξ)))) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hr 3)
    calc
      _ ≤ (V.card : ℝ) * moment i j ν W k l I := mul_le_mul_of_nonneg_right hf.card_shift hM0
      _ ≤ _ := hm
      _ ≤ 2 ^ (k + 2 * l) * (2 ^ (k + 2 * l) * (headCost i j ν W k C *
          ((2 * l : ℝ) ^ 2 * C + 1) ^ k * (2 ^ (2 * l) * (r ^ 3 * Z * Ξ)))) := by gcongr
      _ = _ := by ring
  have hstay := stay_le (l := l) hq.cut hW (one_le_two.trans hk) hA I
  have hfac : ((2 * l).factorial : ℝ) ≤ (2 * l) ^ (2 * l) := by
    exact_mod_cast Nat.factorial_le_pow (2 * l)
  have hquad : ((2 * l : ℝ) ^ 2 * C + 1) ^ k ≤ (4 * C + 1) ^ k * (l ^ (2 * k)) ^ (2 * l) := by
    have h2 : (2 * l : ℝ) ^ 2 * C + 1 ≤ (4 * C + 1) * l ^ 2 := by nlinarith [one_le_pow₀ hl1 (n := 2)]
    refine (pow_le_pow_left₀ (by positivity) h2 k).trans ?_
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ hl1) (by omega)) (by positivity)
  have hM : cost k C K ≤ cost k C K ^ (2 * l) :=
    le_self_pow₀ (one_le_cost (one_le_two.trans hk) hC hf.const) (by omega)
  have hcost : 0 ≤ cost k C K :=
    zero_le_one.trans (one_le_cost (one_le_two.trans hk) hC hf.const)
  set P := (b / (√2 * g))⁻¹ ^ (2 * k) * A'⁻¹ ^ (k - 1)
  have hP : 0 ≤ P := by positivity
  rw [div_pow, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2 * l).factorial / A * moment i j ν W k l I := hstay
    _ ≤ (2 * l) ^ (2 * l) / A * (2 ^ (k + 2 * l) * (2 ^ (k + 2 * l) * (headCost i j ν W k C *
        ((4 * C + 1) ^ k * (l ^ (2 * k)) ^ (2 * l)) * (2 ^ (2 * l) * (Z * Ξ))))) := by
      refine mul_le_mul (div_le_div_of_nonneg_right hfac hA.le) (hmom.trans ?_) hM0 (by positivity)
      gcongr
    _ = cost k C K * ((16 * K ^ 2 * l ^ (2 * k + B + 1)) ^ (2 * l) *
        ((1 + Λ) * P) * (r ^ 3 * b) ^ (2 * l)) := by
      simp only [headCost, cost, Ξ, Z, P, mul_pow]
      rw [show (16 : ℝ) ^ (2 * l) = 2 ^ (2 * l) * 2 ^ (2 * l) * 2 ^ (2 * l) * 2 ^ (2 * l) by
        rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num]
      field_simp
      ring
    _ ≤ cost k C K ^ (2 * l) * ((16 * K ^ 2 * l ^ (2 * k + B + 1)) ^ (2 * l) *
        ((1 + Λ) * P) * (r ^ 3 * b) ^ (2 * l)) := by gcongr
    _ = _ := by simp only [mul_pow]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end

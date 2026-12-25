module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Mark

/-! The size of a word at a large radius, one factor for every label: `t ^ (-ρ)` for a double
label and `t ^ (-1/2)` for an ordinary one at distance `t * R` from all other labels, for
every `ρ > 1`, item 1 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Growth (table envelope)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_sub)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R n : ℕ} {ρ : ℝ}

private theorem value_ofFn (a : Fin n → Atom) (σ : SpinConfiguration N) :
    value i j ν R (List.ofFn a) σ = ∑ x ∈ Fintype.piFinset fun k => (a k).region,
      (((∏ k, (a k).coefficient (x k)) / ∏ k, unit i j ν R (a k).isDouble : ℝ) : ℂ) *
        ∏ k, (Mark.mk (a k).isDouble (a k).sign (x k)).value i j σ := by
  rw [value,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_apply,Atom.value_eq]
  rw [Finset.prod_div_distrib,Finset.prod_univ_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
  push_cast
  ring

private theorem continuous_mark (m : Mark) : Continuous (m.value i j : SpinConfiguration N → ℂ) := by
  have hc := Growth.continuous_site i j m.site
  refine (continuous_signed m.sign).comp ?_
  split_ifs
  · exact hc.pow 2
  · exact hc

/-- A word is bounded by the weights of its labels and one factor for each of them. The labels
may read the same site, then their distance counts as one. -/
theorem word_near (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (a : Fin n → Atom) (d : Fin n → ℕ), (∀ k, 1 ≤ d k) →
      (∀ k l, k ≠ l → ∀ x ∈ (a k).region, ∀ y ∈ (a l).region, d k ≤ max 1 (radius (x - y))) →
        |mean i j ν R (List.ofFn a)| ≤ C * ∏ k, ((a k).weight *
          (toll i j ν ρ (a k).isDouble (d k) / unit i j ν R (a k).isDouble)) := by
  obtain ⟨C,hC,h1⟩ := mark_near h hij hρ n
  have p := Growth.profile h hij
  refine ⟨C,hC,fun R a d hd hs => ?_⟩
  have hu (b : Bool) : 0 < unit i j ν R b := by
    unfold unit
    split_ifs
    · exact p.double_pos R
    · exact Real.sqrt_pos.mpr (p.pos R)
  have hU : 0 < ∏ k, unit i j ν R (a k).isDouble := Finset.prod_pos fun k _ => hu _
  rw [mean]
  simp only [value_ofFn]
  rw [integral_finsetSum _ fun x _ => (Continuous.integrable_of_hasCompactSupport
    (continuous_finsetProd _ fun k _ => continuous_mark _) (.of_compactSpace _)).const_mul _,
    Complex.re_sum]
  simp only [integral_const_mul,Complex.re_ofReal_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 (x : Fin n → Site) (hx : x ∈ Fintype.piFinset fun k => (a k).region) :
      |(∏ k, (a k).coefficient (x k)) / (∏ k, unit i j ν R (a k).isDouble) *
        (∫ σ, ∏ k, (Mark.mk (a k).isDouble (a k).sign (x k)).value i j σ ∂ν.toMeasure).re| ≤
      (∏ k, |(a k).coefficient (x k)|) * (C * ∏ k, toll i j ν ρ (a k).isDouble (d k) /
        unit i j ν R (a k).isDouble) := by
    rw [abs_mul,abs_div,Finset.abs_prod,abs_of_pos hU,Finset.prod_div_distrib]
    have hx' := Fintype.mem_piFinset.mp hx
    have h3 := h1 (fun k => ⟨(a k).isDouble,(a k).sign,x k⟩) d hd
      fun k l hkl => hs k l hkl _ (hx' k) _ (hx' l)
    calc _ ≤ (∏ k, |(a k).coefficient (x k)|) / (∏ k, unit i j ν R (a k).isDouble) *
          (C * ∏ k, toll i j ν ρ (a k).isDouble (d k)) := by
          gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum h2).trans_eq ?_
  rw [← Finset.sum_mul,← Finset.prod_univ_sum (fun k => (a k).region)
    fun k x => |(a k).coefficient x|]
  simp only [Atom.sum_coefficient]
  rw [Finset.prod_mul_distrib]
  ring

/-- The case of distinct sites. -/
theorem word_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (a : Fin n → Atom) (d : Fin n → ℕ), (∀ k, 1 ≤ d k) →
      (∀ k l, k ≠ l → ∀ x ∈ (a k).region, ∀ y ∈ (a l).region, (d k : ℝ) ≤ dist x y) →
        |mean i j ν R (List.ofFn a)| ≤ C * ∏ k, ((a k).weight *
          (toll i j ν ρ (a k).isDouble (d k) / unit i j ν R (a k).isDouble)) := by
  obtain ⟨C,hC,h1⟩ := word_near h hij hρ n
  refine ⟨C,hC,fun R a d hd hs => h1 R a d hd fun k l hkl x hx y hy => le_max_of_le_right ?_⟩
  have h2 := hs k l hkl x hx y hy
  rw [← radius_sub] at h2
  exact_mod_cast h2

/-- The factor of a label at distance `t` from the others, in units of the radius. -/
def rate (ρ : ℝ) (b : Bool) (t : ℝ) : ℝ := if b then (min t 1) ^ (-ρ) else t ^ (-(1/2) : ℝ)

theorem rate_pos (ρ : ℝ) (b : Bool) {t : ℝ} (ht : 0 < t) : 0 < rate ρ b t := by
  unfold rate
  split_ifs <;> positivity

private theorem toll_double (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hr : Regular i j ν)
    (hρ : 1 < ρ) : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t → ∀ᶠ R : ℕ in atTop,
      envelope i j ν ρ ⌊t * R⌋₊ ≤ K * (min t 1) ^ (-ρ) * double i j ν R := by
  have p := Growth.profile h hij
  have hρ0 : 0 ≤ ρ := by linarith
  obtain ⟨C,R₀,h1⟩ := hr ρ hρ
  refine ⟨2 ^ ρ * max C 1,by positivity,fun t ht => ?_⟩
  set s := min t 1
  have hs : 0 < s := by positivity
  obtain ⟨R₁,hR₁⟩ := exists_nat_ge (2 / s)
  filter_upwards [eventually_ge_atTop (max R₀ (max R₁ 1))] with R hR
  have hR0 : R₀ ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have hR2 : 2 ≤ s * R := by
    have : 2 / s ≤ R := hR₁.trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hR))
    rwa [div_le_iff₀' hs] at this
  have hd1 : 1 ≤ ⌊s * R⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hd2 : ⌊s * R⌋₊ ≤ ⌊t * R⌋₊ := Nat.floor_le_floor (by gcongr; exact min_le_left _ _)
  have hd3 : ⌊s * R⌋₊ ≤ R := Nat.floor_le_of_le (mul_le_of_le_one_left hR'.le (min_le_right _ _))
  have hd4 : s * R / 2 ≤ ⌊s * R⌋₊ := by linarith [Nat.lt_floor_add_one (s * R)]
  have hd5 : (0:ℝ) < ⌊s * R⌋₊ := by exact_mod_cast hd1
  have hb := p.double_pos R
  refine (p.envelope_anti hρ0 hd1 hd2).trans ((Growth.envelope_scale hd1 hd3).trans ?_)
  have h3 := (Growth.record_iff hR1).mp (h1 R hR0)
  have h4 : ((R:ℝ) / ⌊s * R⌋₊) ^ ρ ≤ 2 ^ ρ * s ^ (-ρ) := by
    rw [Real.rpow_neg hs.le,← div_eq_mul_inv,← Real.div_rpow two_pos.le hs.le]
    refine Real.rpow_le_rpow (by positivity) ?_ hρ0
    rw [div_le_div_iff₀ hd5 hs]
    linarith
  calc _ ≤ 2 ^ ρ * s ^ (-ρ) * (max C 1 * double i j ν R) := by
        refine mul_le_mul h4 (h3.trans ?_) (p.envelope_pos hR1).le (by positivity)
        gcongr
        exact le_max_left _ _
    _ = _ := by ring

private theorem toll_single (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    {t : ℝ} (ht : 0 < t) : ∀ᶠ R : ℕ in atTop,
      √(axial i j ν (⌊t * R⌋₊ / 4)) ≤ 3 * t ^ (-(1/2) : ℝ) * √(axial i j ν R) := by
  have p := Growth.profile h hij
  obtain ⟨R₁,hR₁⟩ := exists_nat_ge (32 / t)
  filter_upwards [hf.newton (t / 8) t t⁻¹ (by positivity) (by positivity),
    eventually_ge_atTop (max R₁ 1)] with R h1 hR
  have hR' : (0:ℝ) < R := by exact_mod_cast (le_max_right _ _).trans hR
  have hR2 : 32 ≤ t * R := by
    have : 32 / t ≤ R := hR₁.trans (by exact_mod_cast (le_max_left _ _).trans hR)
    rwa [div_le_iff₀' ht] at this
  set r := ⌊t * R⌋₊ / 4
  have h2 : (⌊t * R⌋₊ : ℝ) ≤ t * R := Nat.floor_le (by positivity)
  have h3 := Nat.lt_floor_add_one (t * R)
  have h4 : (⌊t * R⌋₊ : ℝ) ≤ 4 * r + 3 := by exact_mod_cast (by omega : ⌊t * R⌋₊ ≤ 4 * r + 3)
  have h5 : (4 * r : ℝ) ≤ ⌊t * R⌋₊ := by exact_mod_cast (by omega : 4 * r ≤ ⌊t * R⌋₊)
  have h6 : ‖Tensor.point R (axis r)‖ = r / R := by
    have h7 : Tensor.point R (axis r) = EuclideanSpace.single 0 ((r:ℝ) / R) := by
      ext l
      rw [Tensor.point_apply,axis]
      by_cases hl : l = 0
      · subst hl
        simp
      · simp [hl]
    rw [h7,PiLp.norm_single,Real.norm_of_nonneg (by positivity)]
  have h8 : t / 8 ≤ (r:ℝ) / R := by
    rw [le_div_iff₀ hR']
    linarith
  have h9 := (abs_le.mp (h1 (axis r) (h6 ▸ h8) (by
    rw [h6,div_le_iff₀ hR']
    linarith))).2
  have hg := p.pos R
  have h10 : axial i j ν r ≤ 9 * t⁻¹ * axial i j ν R := by
    rw [← div_le_iff₀ hg]
    have h11 : ‖Tensor.point R (axis r)‖⁻¹ ≤ 8 * t⁻¹ := by
      rw [h6]
      refine (inv_anti₀ (by positivity) h8).trans_eq ?_
      field_simp
    have h12 : axial i j ν r = charge i j 1 ν (axis r) := rfl
    rw [h12]
    linarith
  refine (Real.sqrt_le_sqrt h10).trans_eq ?_
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num),Real.sqrt_inv,
    show (9:ℝ) = 3 ^ 2 by norm_num,Real.sqrt_sq (by norm_num),Real.rpow_neg ht.le,
    Real.sqrt_eq_rpow t]

/-- The size of a word whose `k`-th label is at distance `t k * R` from all others, when the
smoothed amplitude of the double labels grows at most with the exponent `ρ`. -/
theorem size_toll (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    {ρ' : ℝ} (hρ : 0 ≤ ρ') (hE : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t → ∀ᶠ R : ℕ in atTop,
      envelope i j ν ρ' ⌊t * R⌋₊ ≤ K * (min t 1) ^ (-ρ) * double i j ν R) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Fin n → ℝ, (∀ k, 0 < t k) → ∀ᶠ R : ℕ in atTop, ∀ a : Fin n → Atom,
      (∀ k l, k ≠ l → ∀ x ∈ (a k).region, ∀ y ∈ (a l).region, t k * R ≤ dist x y) →
        |mean i j ν R (List.ofFn a)| ≤
          C * ∏ k, ((a k).weight * rate ρ (a k).isDouble (t k)) := by
  obtain ⟨C,hC,h1⟩ := word_bound h hij hρ n
  obtain ⟨K,hK,h2⟩ := hE
  have p := Growth.profile h hij
  refine ⟨C * (max K 3) ^ n,by positivity,fun t ht => ?_⟩
  have h3 (k : Fin n) : ∀ᶠ R : ℕ in atTop, 1 ≤ t k * R :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (ht k)).eventually_ge_atTop 1
  filter_upwards [eventually_all.mpr fun k => h2 (t k) (ht k),
    eventually_all.mpr fun k => toll_single h hij hf (ht k),eventually_all.mpr h3]
    with R h4 h5 h6 a ha
  refine (h1 R a (fun k => ⌊t k * R⌋₊) (fun k => Nat.le_floor (by exact_mod_cast h6 k))
    fun k l hkl x hx y hy => (Nat.floor_le (by linarith [h6 k])).trans (ha k l hkl x hx y hy)).trans ?_
  have h7 (k : Fin n) : toll i j ν ρ' (a k).isDouble ⌊t k * R⌋₊ / unit i j ν R (a k).isDouble ≤
      max K 3 * rate ρ (a k).isDouble (t k) := by
    have ht' := ht k
    cases (a k).isDouble with
    | true =>
      simp only [toll,unit,rate,ite_true]
      rw [div_le_iff₀ (p.double_pos R)]
      refine (h4 k).trans ?_
      gcongr
      · exact (p.double_pos R).le
      · exact le_max_left _ _
    | false =>
      simp only [toll,unit,rate,Bool.false_eq_true,ite_false]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (p.pos R))]
      refine (h5 k).trans ?_
      gcongr
      exact le_max_right _ _
  have h8 (k : Fin n) : 0 ≤ toll i j ν ρ' (a k).isDouble ⌊t k * R⌋₊ / unit i j ν R (a k).isDouble := by
    cases (a k).isDouble with
    | true =>
      simp only [toll,unit,ite_true]
      exact div_nonneg (p.envelope_pos (Nat.le_floor (by exact_mod_cast h6 k))).le (p.double_pos R).le
    | false =>
      simp only [toll,unit,Bool.false_eq_true,ite_false]
      positivity
  have h9 := (Finset.prod_le_prod₀ (s := Finset.univ) fun k _ => mul_nonneg (a k).weight_nonneg (h8 k)) fun k _ =>
    mul_le_mul_of_nonneg_left (h7 k) (a k).weight_nonneg
  refine (mul_le_mul_of_nonneg_left h9 hC.le).trans_eq ?_
  simp only [mul_left_comm _ (max K 3)]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

/-- The size for every exponent above one. The constant depends on the number of labels only. -/
theorem size (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hρ : 1 < ρ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Fin n → ℝ, (∀ k, 0 < t k) → ∀ᶠ R : ℕ in atTop, ∀ a : Fin n → Atom,
      (∀ k l, k ≠ l → ∀ x ∈ (a k).region, ∀ y ∈ (a l).region, t k * R ≤ dist x y) →
        |mean i j ν R (List.ofFn a)| ≤
          C * ∏ k, ((a k).weight * rate ρ (a k).isDouble (t k)) :=
  size_toll h hij hf (by linarith) (toll_double h hij hr hρ) n

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end

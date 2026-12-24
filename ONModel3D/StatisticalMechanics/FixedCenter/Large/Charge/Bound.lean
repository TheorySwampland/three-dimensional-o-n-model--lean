module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Cost
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Cycle

/-! Positivity and a priori bounds of the layer norms, and the growth of the
cyclic integrals, continuity/density-energy.md, lines 41–60. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory LeeYang PhaseDiagram Filter
open scoped InnerProductSpace ComplexConjugate Topology

variable {N : ℕ+} {B : Type*} [Fintype B] {β : ℝ} {V : C(B → Spin N, ℝ)}

/-- The kernel whose largest value is the level. -/
def layerKernel (β : ℝ) (T : B → Turn N) (t : B → ℝ) (V : C(B → Spin N, ℝ)) :
    C((B → Spin N) × (B → Spin N), ℂ) :=
  transfer V (expKernel (exponent β T fun x => (t x : ℂ)))

theorem layerKernel_hermitian (hβ : 0 ≤ β) (T : B → Turn N) (t : B → ℝ) :
    Hermitian (layerKernel β T t V) := by
  rw [layerKernel, ← gram_wave_real hβ]
  exact transfer_hermitian V (hermitian_gram _)

theorem layerKernel_positive (hβ : 0 ≤ β) (T : B → Turn N) (t : B → ℝ) :
    Positive (prior B N) (op (prior B N) (layerKernel β T t V)) := by
  rw [layerKernel, ← gram_wave_real hβ]
  exact transfer_positive V (hermitian_gram _) (positive_gram _)

theorem layerKernel_zero (β : ℝ) (T : B → Turn N) (V : C(B → Spin N, ℝ)) (p : (B → Spin N) × (B → Spin N)) :
    layerKernel β T 0 V p = ((Real.exp (V p.1 / 2) *
      Real.exp (β * ∑ x, ⟪(p.1 x).val, (p.2 x).val⟫_ℝ) * Real.exp (V p.2 / 2) : ℝ) : ℂ) := by
  change (Real.exp (V p.1 / 2) : ℂ) * Complex.exp (β * ∑ x, (T x).link ((0:ℝ) : ℂ) (p.1 x).val
    (p.2 x).val) * (Real.exp (V p.2 / 2) : ℂ) = _
  simp only [Complex.ofReal_zero, Turn.link_zero]
  push_cast
  rfl

theorem integral_pos {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ] {f : Z → ℝ}
    (hf : Continuous f) (h : ∀ z, 0 < f z) : 0 < ∫ z, f z ∂ρ := by
  rw [integral_pos_iff_support_of_nonneg (fun z => (h z).le) (integrable_of_continuous ρ hf),
    Set.eq_univ_of_forall (s := Function.support f) fun z => (h z).ne', measure_univ]
  exact zero_lt_one

theorem level_zero_pos (β : ℝ) (T : B → Turn N) (V : C(B → Spin N, ℝ)) : 0 < level β T 0 V := by
  let k : (B → Spin N) × (B → Spin N) → ℝ := fun p => Real.exp (V p.1 / 2) *
    Real.exp (β * ∑ x, ⟪(p.1 x).val, (p.2 x).val⟫_ℝ) * Real.exp (V p.2 / 2)
  have hk (p) : layerKernel β T 0 V p = (k p : ℂ) := layerKernel_zero β T V p
  have hc : Continuous k := by unfold k; fun_prop
  have hp (p) : 0 < k p := by unfold k; positivity
  have hs (s : B → Spin N) : Continuous fun u => k (s, u) := hc.comp (Continuous.prodMk_right s)
  have h1 : dot (prior B N) 1 (op (prior B N) (layerKernel β T 0 V) 1) =
      ((∫ s, ∫ u, k (s, u) ∂prior B N ∂prior B N : ℝ) : ℂ) := by
    rw [dot_op, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    change conj (1:ℂ) * layerKernel β T 0 V (s, u) * 1 = _
    rw [map_one, one_mul, mul_one, hk]
  have h2 := (bounded_top (μ := prior B N) (layerKernel β T 0 V)).2 1
  rw [moment_one, h1, Complex.ofReal_re, moment_zero] at h2
  have h3 : (∫ s, ‖(1 : C(B → Spin N, ℂ)) s‖^2 ∂prior B N) = 1 := by
    simp
  rw [h3, mul_one] at h2
  refine lt_of_lt_of_le ?_ h2
  have hi (s : B → Spin N) : 0 < ∫ u, k (s, u) ∂prior B N := integral_pos (hs s) fun u => hp _
  have hci : Continuous fun s => ∫ u, k (s, u) ∂prior B N := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := prior B N) (f := fun s u => k (s, u)) hc isCompact_univ
  exact integral_pos hci hi

theorem level_neg (β : ℝ) (T : B → Turn N) (t : B → ℝ) (V : C(B → Spin N, ℝ)) :
    level β T (fun x => -t x) V = level β T t V := by
  change top _ (layerKernel β T (fun x => -t x) V) = top _ (layerKernel β T t V)
  rw [← top_conj (layerKernel β T t V)]
  congr 1
  ext p
  change (Real.exp (V p.1 / 2) : ℂ) * Complex.exp (β * ∑ x, (T x).link ((-t x : ℝ) : ℂ) (p.1 x).val
      (p.2 x).val) * (Real.exp (V p.2 / 2) : ℂ) =
    conj ((Real.exp (V p.1 / 2) : ℂ) * Complex.exp (β * ∑ x, (T x).link (t x : ℂ) (p.1 x).val
      (p.2 x).val) * (Real.exp (V p.2 / 2) : ℂ))
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, map_sum]
  congr 4
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Turn.link, map_sub, map_add, map_mul, map_one, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.cosh_conj, ← Complex.sinh_conj, Complex.ofReal_neg, Complex.cosh_neg, Complex.sinh_neg]
  ring

theorem level_zero_le (hβ : 0 ≤ β) (T : B → Turn N) (t : B → ℝ) (V : C(B → Spin N, ℝ)) :
    level β T 0 V ≤ level β T t V := by
  have h := level_convex hβ T (fun x => -t x) (fun x => 2 * t x) V 0 (x := 1/2) (by norm_num)
    (by norm_num)
  have h1 : (fun x => -t x + 1/2 * (2 * t x)) = (0 : B → ℝ) := by
    funext x
    change -t x + 1/2 * (2 * t x) = 0
    ring
  have h2 : (fun x => -t x + 2 * t x) = t := by
    funext x
    ring
  rw [h1, h2, smul_zero, add_zero, level_neg] at h
  refine h.trans_eq ?_
  rw [← Real.rpow_add_of_nonneg (level_nonneg _ _ _ _) (by norm_num) (by norm_num)]
  norm_num

theorem level_pos (hβ : 0 ≤ β) (T : B → Turn N) (t : B → ℝ) (V : C(B → Spin N, ℝ)) :
    0 < level β T t V := (level_zero_pos β T V).trans_le (level_zero_le hβ T t V)

theorem level_le_exp (hβ : 0 ≤ β) (T : B → Turn N) (t : B → ℝ) (V : C(B → Spin N, ℝ)) :
    level β T t V ≤ Real.exp (β * ∑ x, (Real.cosh (t x) - 1)) * level β T 0 V := by
  refine top_dominated (layerKernel_zero β T V) (Real.exp_pos _).le fun p => ?_
  change ‖(Real.exp (V p.1 / 2) : ℂ) * Complex.exp (β * ∑ x, (T x).link (t x : ℂ) (p.1 x).val
      (p.2 x).val) * (Real.exp (V p.2 / 2) : ℂ)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
    (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
  have hr : ((β : ℂ) * ∑ x, (T x).link (t x : ℂ) (p.1 x).val (p.2 x).val).re ≤
      β * ∑ x, (Real.cosh (t x) - 1) + β * ∑ x, ⟪(p.1 x).val, (p.2 x).val⟫_ℝ := by
    rw [Complex.re_ofReal_mul, Complex.re_sum, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hβ
    have hl : ((T x).link (t x : ℂ) (p.1 x).val (p.2 x).val).re = ⟪(p.1 x).val, (p.2 x).val⟫_ℝ +
        (Real.cosh (t x) - 1) * ⟪(T x).op (p.1 x).val, (T x).op (p.2 x).val⟫_ℝ := by
      rw [Turn.link, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      have : ((⟪(p.1 x).val, (p.2 x).val⟫_ℝ : ℝ) : ℂ) + ((Real.cosh (t x) : ℂ) - 1) *
          ((⟪(T x).op (p.1 x).val, (T x).op (p.2 x).val⟫_ℝ : ℝ) : ℂ) -
          Complex.I * (Real.sinh (t x) : ℂ) * ((⟪(p.1 x).val, (T x).op (p.2 x).val⟫_ℝ : ℝ) : ℂ) =
          ((⟪(p.1 x).val, (p.2 x).val⟫_ℝ + (Real.cosh (t x) - 1) *
            ⟪(T x).op (p.1 x).val, (T x).op (p.2 x).val⟫_ℝ : ℝ) : ℂ) +
          ((-(Real.sinh (t x) * ⟪(p.1 x).val, (T x).op (p.2 x).val⟫_ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
        add_zero]
    have hn (s : Spin N) : ‖(T x).op s.val‖ ≤ 1 :=
      ((T x).norm_op_le _).trans_eq (norm_eq_of_mem_sphere s)
    have hi : ⟪(T x).op (p.1 x).val, (T x).op (p.2 x).val⟫_ℝ ≤ 1 := (real_inner_le_norm _ _).trans
      ((mul_le_mul (hn _) (hn _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    rw [hl]
    have hh := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (Real.one_le_cosh (t x)))
    linarith only [hh]
  calc
    _ ≤ Real.exp (V p.1 / 2) * Real.exp (β * ∑ x, (Real.cosh (t x) - 1) +
        β * ∑ x, ⟪(p.1 x).val, (p.2 x).val⟫_ℝ) * Real.exp (V p.2 / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr)
        (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by
      rw [Real.exp_add]
      ring

theorem cycle_pos (hβ : 0 ≤ β) (T : B → Turn N) (t : B → ℝ) (V : C(B → Spin N, ℝ)) (m : ℕ) :
    0 < cycle (prior B N) (layerKernel β T t V) m :=
  (pow_pos (level_pos hβ T t V) _).trans_le
    (top_pow_le_cycle (layerKernel_hermitian hβ T t) (layerKernel_positive hβ T t) m)

theorem log_cycle_ge (hβ : 0 ≤ β) (T : B → Turn N) (t : B → ℝ) (V : C(B → Spin N, ℝ)) (m : ℕ) :
    ((m:ℝ) + 2) * Real.log (level β T t V) ≤
      Real.log (cycle (prior B N) (layerKernel β T t V) m) := by
  have h := Real.log_le_log (pow_pos (level_pos hβ T t V) _)
    (top_pow_le_cycle (layerKernel_hermitian hβ T t) (layerKernel_positive hβ T t) m)
  rw [Real.log_pow] at h
  push_cast at h
  exact h

theorem log_cycle_le (hβ : 0 ≤ β) (T : B → Turn N) (t : B → ℝ) (V : C(B → Spin N, ℝ)) (m : ℕ) :
    Real.log (cycle (prior B N) (layerKernel β T t V) m) ≤ m * Real.log (level β T t V) +
      Real.log (cycle (prior B N) (layerKernel β T t V) 0) := by
  have h := Real.log_le_log (cycle_pos hβ T t V m)
    (cycle_le (layerKernel_hermitian hβ T t) (layerKernel_positive hβ T t) (bounded_top _) m)
  change _ ≤ Real.log ((level β T t V)^m * _) at h
  rwa [Real.log_mul (pow_pos (level_pos hβ T t V) m).ne' (cycle_pos hβ T t V 0).ne',
    Real.log_pow] at h

theorem tendsto_log_cycle (hβ : 0 ≤ β) (T : B → Turn N) (t : B → ℝ) (V : C(B → Spin N, ℝ)) :
    Tendsto (fun m : ℕ => Real.log (cycle (prior B N) (layerKernel β T t V) m) / ((m:ℝ) + 2))
      atTop (𝓝 (Real.log (level β T t V))) := by
  let l := Real.log (level β T t V)
  let c := Real.log (cycle (prior B N) (layerKernel β T t V) 0)
  have h0 : Tendsto (fun m : ℕ => (c - 2 * l) / ((m:ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h1 := h0.const_add l
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun m => ?_) fun m => ?_
  · have hm : (0:ℝ) < (m:ℝ) + 2 := by positivity
    rw [le_div_iff₀ hm, mul_comm]
    exact log_cycle_ge hβ T t V m
  · have hm : (0:ℝ) < (m:ℝ) + 2 := by positivity
    change _ ≤ l + (c - 2 * l) / ((m:ℝ) + 2)
    rw [div_le_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne']
    refine (log_cycle_le hβ T t V m).trans_eq ?_
    change m * l + c = _
    ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end

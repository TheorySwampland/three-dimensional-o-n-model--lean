module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Variation
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-! The two corrections of the trial function: a cutoff near the inner set times the defect
of the reading, whose energy is small, and the cutoff at infinity and near the outer point,
plateau/hit.md, (1), the lower half of the capacity formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space)
open Chain (newton cap)
open Far.Capacity (norm_fderiv_sq)
open scoped Topology Manifold

variable {K W : Set Space} {f χ η V D : Space → ℝ} {x y : Space}

/-- A cutoff between a compact set and an open neighbourhood. -/
theorem exists_bump (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ (χ : Space → ℝ) (O T : Set Space), ContDiff ℝ 2 χ ∧ IsOpen O ∧ K ⊆ O ∧ IsCompact T ∧ T ⊆ W ∧
      (∀ x ∈ O, χ x = 1) ∧ (∀ x ∉ T, χ x = 0) ∧ ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨T, hT, hKT, hTW⟩ := exists_compact_between hK hW hKW
  obtain ⟨χ, h1, h2, h3⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := 2)
    𝓘(ℝ, Space) hK.isClosed hKT
  obtain ⟨O, hO, hKO, hO1⟩ := mem_nhdsSet_iff_exists.mp h1
  exact ⟨χ, O, T, χ.contMDiff.contDiff, hO, hKO, hT, hTW, fun x hx => hO1 hx, h2, fun x => h3 x⟩

theorem integrable_energy {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Integrable fun x => ‖fderiv ℝ φ x‖ ^ 2 := by
  have h1 : HasCompactSupport fun x => ‖fderiv ℝ φ x‖ ^ 2 :=
    (hc.fderiv ℝ).comp_left (g := fun L => ‖L‖ ^ 2) (by simp)
  exact ((hφ.continuous_fderiv two_ne_zero).norm.pow 2).integrable_of_hasCompactSupport h1

/-- The energy of a small function times a cutoff. -/
theorem energy_bump {T : Set Space} (hT : IsCompact T) (hχ : ContDiff ℝ 2 χ) (h0 : ∀ x ∉ T, χ x = 0)
    (h1 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {B : ℝ} (hB : ∀ x, ‖fderiv ℝ χ x‖ ≤ B) (hD : ContDiff ℝ 2 D)
    {p q : ℝ} (hp : ∀ x ∈ T, D x ^ 2 ≤ p) (hq : ∀ x ∈ T, ‖fderiv ℝ D x‖ ^ 2 ≤ q) :
    ∫ x, ‖fderiv ℝ (fun x => χ x * D x) x‖ ^ 2 ≤ 2 * (q + B ^ 2 * p) * volume.real T := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hb (x : Space) : ‖fderiv ℝ (fun x => χ x * D x) x‖ ^ 2 ≤
      T.indicator (fun _ => 2 * (q + B ^ 2 * p)) x := by
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      have h2 : fderiv ℝ (fun x => χ x * D x) x = χ x • fderiv ℝ D x + D x • fderiv ℝ χ x :=
        ((hχ.differentiable two_ne_zero x).hasFDerivAt.mul
          (hD.differentiable two_ne_zero x).hasFDerivAt).fderiv
      have h3 : ‖fderiv ℝ (fun x => χ x * D x) x‖ ≤ ‖fderiv ℝ D x‖ + |D x| * B := by
        rw [h2]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h1 x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (h1 x).2
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
      refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
      have h4 : (|D x| * B) ^ 2 ≤ B ^ 2 * p := by
        rw [mul_pow, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_left (hp x hx) (sq_nonneg _)
      nlinarith [hq x hx, sq_nonneg (‖fderiv ℝ D x‖ - |D x| * B)]
    · rw [indicator_of_notMem hx]
      have h2 : (fun x => χ x * D x) =ᶠ[𝓝 x] fun _ => 0 :=
        (hT.isClosed.isOpen_compl.mem_nhds hx |> fun h => mem_of_superset h fun w hw => by
          change χ w * D w = 0
          rw [h0 w hw, zero_mul])
      rw [h2.fderiv_eq]
      simp
  have hi : Integrable (T.indicator fun _ : Space => 2 * (q + B ^ 2 * p)) :=
    (integrable_indicator_iff hT.measurableSet).mpr (integrableOn_const hT.measure_lt_top.ne)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hi (ae_of_all _ hb)).trans_eq ?_
  rw [integral_indicator hT.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]

/-- The cutoff at infinity and near a point. -/
def window (M r : ℝ) (y x : Space) : ℝ := cap M (x - 0) * (1 - cap r (x - y))

theorem contDiff_window (M r : ℝ) (y : Space) : ContDiff ℝ 2 (window M r y) :=
  (Chain.contDiff_shift (Chain.contDiff_cap M) 0).mul
    (contDiff_const.sub (Chain.contDiff_shift (Chain.contDiff_cap r) y))

theorem window_one {M r : ℝ} (hM : 0 < M) (hr : 0 < r) (h1 : ‖x‖ ≤ M) (h2 : 3 / 2 * r ≤ ‖x - y‖) :
    window M r y x = 1 := by
  rw [window, Chain.cap_one hM (by rwa [sub_zero]), Chain.cap_zero hr h2, sub_zero, one_mul]

/-- The energy of a cut-off potential. -/
theorem exists_window_energy (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {d : ℝ} (hd : 0 < d)
    (hy : ∀ x, f x ≠ 0 → d ≤ ‖x - y‖) (M₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ M r : ℝ, 0 < M ∧ M₀ ≤ M ∧
      0 < r ∧ 3 / 2 * r ≤ d ∧ ∫ x, ‖fderiv ℝ (fun x => window M r y x * newton f x) x‖ ^ 2 ≤
        4 * Real.pi * pair f f + ε := by
  obtain ⟨L, hL0, hL⟩ := exists_ball hc
  obtain ⟨C, hC, hcost⟩ := exists_cap_cost
  have cV := continuous_newton hf.continuous hc
  obtain ⟨P', hP'⟩ := (isCompact_closedBall y d).exists_bound_of_continuousOn cV.continuousOn
  let P := |P'|
  let A := 2 * ∫ y, |f y|
  have hA : 0 ≤ A := mul_nonneg zero_le_two (integral_nonneg fun y => abs_nonneg _)
  let r := min (d / 2) (ε / (4 * (C * P ^ 2 + 1)))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrd : 3 / 2 * r ≤ d := by linarith [min_le_left (d / 2) (ε / (4 * (C * P ^ 2 + 1)))]
  let M := max (max M₀ (2 * L)) (4 * (C * A ^ 2 + 1) / ε)
  have hM1 : M₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM2 : 2 * L ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM0 : 0 < M := by linarith
  have c1 : C * P ^ 2 * r ≤ ε / 4 := by
    have h1 : r ≤ ε / (4 * (C * P ^ 2 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have c2 : C * (A / M) ^ 2 * M ≤ ε / 4 := by
    have h1 : 4 * (C * A ^ 2 + 1) / ε ≤ M := le_max_right _ _
    rw [div_le_iff₀ hε] at h1
    have h2 : C * (A / M) ^ 2 * M = C * A ^ 2 / M := by field_simp
    rw [h2, div_le_iff₀ hM0]
    nlinarith
  have hcM : ContDiff ℝ 2 fun x : Space => cap M (x - 0) := Chain.contDiff_shift (Chain.contDiff_cap M) 0
  have hcr : ContDiff ℝ 2 fun x : Space => cap r (x - y) := Chain.contDiff_shift (Chain.contDiff_cap r) y
  have hηc : HasCompactSupport (window M r y) := (compact_cap hM0 0).mul_right
  refine ⟨M, r, hM0, hM1, hr, hrd, ?_⟩
  rw [energy_newton hf hc (contDiff_window M r y) hηc fun x hx =>
    window_one hM0 hr (by linarith [not_le.mp fun h => hx (hL x h)]) (hrd.trans (hy x hx))]
  refine add_le_add_right ?_ _
  have g1 := hcost (newton f) (A / M) M 0 cV hM0 fun x hx _ => by
    rw [sub_zero] at hx
    exact (abs_newton_le hf.continuous hc hL (by linarith) (by linarith)).trans
      (div_le_div_of_nonneg_left hA hM0 hx)
  have g2 := hcost (newton f) P r y cV hr fun x _ hx =>
    (hP' x (mem_closedBall_iff_norm.mpr (hx.trans hrd))).trans (le_abs_self P')
  have hint (φ : Space → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
      Integrable fun x => newton f x ^ 2 * ‖fderiv ℝ φ x‖ ^ 2 := by
    have h1 : HasCompactSupport fun x => ‖fderiv ℝ φ x‖ ^ 2 :=
      (hφc.fderiv ℝ).comp_left (g := fun L => ‖L‖ ^ 2) (by simp)
    have h2 : Continuous fun x => newton f x ^ 2 * ‖fderiv ℝ φ x‖ ^ 2 :=
      (cV.pow 2).mul ((hφ.continuous_fderiv two_ne_zero).norm.pow 2)
    exact h2.integrable_of_hasCompactSupport h1.mul_left
  have i1 := (hint _ hcM (compact_cap hM0 0)).const_mul 2
  have i2 := (hint _ hcr (compact_cap hr y)).const_mul 2
  have hb (x : Space) : newton f x ^ 2 * ‖fderiv ℝ (window M r y) x‖ ^ 2 ≤
      2 * (newton f x ^ 2 * ‖fderiv ℝ (fun x => cap M (x - 0)) x‖ ^ 2) +
        2 * (newton f x ^ 2 * ‖fderiv ℝ (fun x => cap r (x - y)) x‖ ^ 2) := by
    have h1 : fderiv ℝ (window M r y) x = cap M (x - 0) • (-fderiv ℝ (fun x => cap r (x - y)) x) +
        (1 - cap r (x - y)) • fderiv ℝ (fun x => cap M (x - 0)) x :=
      ((hcM.differentiable two_ne_zero x).hasFDerivAt.mul
        ((hcr.differentiable two_ne_zero x).hasFDerivAt.const_sub 1)).fderiv
    have h2 : ‖fderiv ℝ (window M r y) x‖ ≤ ‖fderiv ℝ (fun x => cap r (x - y)) x‖ +
        ‖fderiv ℝ (fun x => cap M (x - 0)) x‖ := by
      rw [h1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (Chain.cap_nonneg _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Chain.cap_le_one _ _)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [Chain.cap_le_one r (x - y)])]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [Chain.cap_nonneg r (x - y)])
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : ‖fderiv ℝ (window M r y) x‖ ^ 2 ≤ 2 * ‖fderiv ℝ (fun x => cap M (x - 0)) x‖ ^ 2 +
        2 * ‖fderiv ℝ (fun x => cap r (x - y)) x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖fderiv ℝ (fun x => cap r (x - y)) x‖ -
        ‖fderiv ℝ (fun x => cap M (x - 0)) x‖)]
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (newton f x))
    linarith
  refine (integral_mono (hint _ (contDiff_window M r y) hηc) (i1.fun_add i2) hb).trans ?_
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end

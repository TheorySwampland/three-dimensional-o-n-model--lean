module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Bump
import Mathlib.Tactic

/-! The lower half of the capacity formula, plateau/hit.md, (1). For a compact set in an open
set and a point outside its closure there are a function of the class of the capacity bound
and a window in the open set such that the energy of the function is at most the gain of the
window, up to an error. The function is the potential of an averaged almost optimal window,
corrected near the compact set by the defect of its reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space)
open Chain (newton cap)
open Far.Capacity (norm_fderiv_sq)
open scoped Topology

variable {K W : Set Space} {y : Space} {ε : ℝ}

/-- The dual form of the capacity for a compact set in an open set. -/
theorem dual_open (hK : IsCompact K) (hKW : K ⊆ W) (hW : IsOpen W) (hWb : Bornology.IsBounded W)
    (hy : y ∉ closure W) (hε : 0 < ε) : ∃ (ψ : Space → ℝ) (O : Set Space) (f : Space → ℝ),
      IsOpen O ∧ K ⊆ O ∧ ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ y ∉ closure O ∧
        (∀ x ∈ O, ψ x = ‖x - y‖⁻¹) ∧ (∀ᶠ x in 𝓝 y, ψ x = 0) ∧ ContDiff ℝ 2 f ∧ tsupport f ⊆ W ∧
          (4 * Real.pi)⁻¹ * (∫ x, ‖fderiv ℝ ψ x‖ ^ 2) ≤
            2 * newton f y - (∫ x, f x * newton f x) + ε := by
  have hpi := Real.pi_pos
  -- the distances
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hy
  have hdW (z : Space) (hz : z ∈ W) : d ≤ ‖z - y‖ := by
    by_contra! h
    exact hball (mem_ball_iff_norm.mpr h) (subset_closure hz)
  obtain ⟨χ, O₁, T, hχ, hO₁, hKO, hT, hTW, hχ1, hχ0, hχr⟩ := exists_bump hK hW hKW
  obtain ⟨m, hm, hmT⟩ := hT.exists_cthickening_subset_open hW hTW
  let r₀ := d / 3
  have hr₀ : 0 < r₀ := by positivity
  let r := min (m / 2) (d / 6)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrm : 3 / 2 * r ≤ m := by linarith [min_le_left (m / 2) (d / 6)]
  have hrd : 3 / 2 * r ≤ d / 4 := by linarith [min_le_right (m / 2) (d / 6)]
  let ρ := density r
  have cρ : ContDiff ℝ 2 ρ := (contDiff_density r).of_le (by norm_num)
  have ρc : HasCompactSupport ρ := compact_density hr
  let k₀ (z : Space) : ℝ := density r₀ (z - y)
  have ck₀ : ContDiff ℝ 2 k₀ :=
    ((contDiff_density r₀).of_le (by norm_num)).comp (contDiff_id.sub contDiff_const)
  have k₀c : HasCompactSupport k₀ := (compact_density hr₀).comp_homeomorph (Homeomorph.subRight y)
  have hin (σ : Space → ℝ) (hσ : ∀ z, 3 / 2 * r < ‖z‖ → σ z = 0) (x : Space) (hx : x ∈ T) :
      tsupport (fun z => σ (z - x)) ⊆ W := by
    refine (closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_cthickening hx m).trans hmT)
    rw [mem_closedBall_iff_norm]
    by_contra! h
    exact hz (hσ _ (hrm.trans_lt h))
  -- the constants which do not depend on the window
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖fderiv ℝ χ x‖ ≤ B := by
    have hχc : HasCompactSupport χ := .of_support_subset_isCompact hT fun x hx => by
      by_contra h
      exact hx (hχ0 x h)
    exact (hχc.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv two_ne_zero)
  let p := pair ρ ρ
  let q := ∑ i, pair (Newton.slope ρ i) (Newton.slope ρ i)
  have hp : 0 ≤ p := pair_nonneg cρ ρc
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ =>
    pair_nonneg (contDiff_slope_density r i) (compact_slope ρc i)
  let v := volume.real T
  have hv : 0 ≤ v := measureReal_nonneg
  let c := 2 * (q + B ^ 2 * p) * v
  have hc : 0 ≤ c := by positivity
  have hb : 0 ≤ pair k₀ k₀ := pair_nonneg ck₀ k₀c
  let n := 4 * pair k₀ k₀ + 2
  have hn : 0 < n := by positivity
  let τ := min 1 (ε / (2 * (3 * n + 2 + 2 * c)))
  have hτ : 0 < τ := lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτε : τ * (3 * n + 2 + 2 * c) ≤ ε / 2 := by
    have h1 : τ ≤ ε / (2 * (3 * n + 2 + 2 * c)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- the window
  obtain ⟨f, hf, hfn, hopt⟩ := exists_optimal hWb ck₀ k₀c hτ hτ1
  have hfc := hf.compact hWb
  let h := blur ρ f
  have ch : ContDiff ℝ 2 h := contDiff_blur (n := 2) cρ.continuous hf.smooth hfc
  have hcc : HasCompactSupport h := compact_blur ρc hfc
  have hsupp (x : Space) (hx : h x ≠ 0) : d / 2 ≤ ‖x - y‖ := by
    obtain ⟨a, ha⟩ : ∃ a, ρ a * f (x - a) ≠ 0 := by
      by_contra! h0
      exact hx (by rw [show h x = ∫ a, ρ a * f (x - a) from rfl]; simp [h0])
    have h1 : ‖a‖ < 3 / 2 * r := not_le.mp fun h2 =>
      left_ne_zero_of_mul ha (density_zero hr h2)
    have h2 := hdW _ (hf.inside (subset_closure (right_ne_zero_of_mul ha)))
    have h3 : ‖x - a - y‖ ≤ ‖x - y‖ + ‖a‖ := by
      rw [show x - a - y = (x - y) - a by abel]
      exact norm_sub_le _ _
    linarith
  obtain ⟨M₀, hM₀⟩ := hWb.exists_norm_le
  obtain ⟨M, r₁, hM, hMM, hr₁, hr₁d, hE₁⟩ := exists_window_energy ch hcc (y := y)
    (by positivity : 0 < d / 2) hsupp M₀ hε
  let D := defect ρ f y
  have cD : ContDiff ℝ 2 D := contDiff_defect cρ ρc hf.smooth hfc
  have hD (x : Space) (hx : x ∈ T) : D x ^ 2 ≤ τ ^ 2 * p :=
    defect_sq_le (e := 1) cρ ρc (.inl rfl) (fun z => by rw [one_mul]; exact density_even r z) hr₀
      (fun z hz => by have := hdW z hz; simp only [r₀]; linarith) hf hfc hopt
        (hin ρ (fun z hz => density_zero hr hz.le) x hx)
  have hD' (x : Space) (hx : x ∈ T) : ‖fderiv ℝ D x‖ ^ 2 ≤ τ ^ 2 * q := by
    rw [norm_fderiv_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : Newton.slope D i x = defect (Newton.slope ρ i) f y x :=
      slope_defect cρ ρc hf.smooth hfc i x
    rw [h1]
    exact defect_sq_le (e := -1) (contDiff_slope_density r i) (compact_slope ρc i) (.inr rfl)
      (slope_density_odd r i) hr₀ (fun z hz => by have := hdW z hz; simp only [r₀]; linarith)
        hf hfc hopt (hin _ (fun z hz => slope_density_zero hr i hz) x hx)
  -- the trial function
  let η := window M r₁ y
  let ψ₁ (x : Space) : ℝ := η x * newton h x
  let ψ₂ (x : Space) : ℝ := χ x * D x
  have c₁ : ContDiff ℝ 2 ψ₁ := (contDiff_window M r₁ y).mul (contDiff_newton (n := 2) ch hcc)
  have c₂ : ContDiff ℝ 2 ψ₂ := hχ.mul cD
  have k₁ : HasCompactSupport ψ₁ :=
    ((compact_cap hM 0).mul_right (f' := fun x => 1 - cap r₁ (x - y))).mul_right
  have k₂ : HasCompactSupport ψ₂ := .of_support_subset_isCompact hT fun x hx => by
    by_contra h0
    exact hx (by simp only [ψ₂, hχ0 x h0, zero_mul])
  have hOW : O₁ ∩ W ⊆ W := inter_subset_right
  refine ⟨fun x => ψ₁ x + ψ₂ x, O₁ ∩ W, f, hO₁.inter hW, subset_inter hKO hKW, c₁.add c₂,
    k₁.add k₂, fun h0 => hy (closure_mono hOW h0), fun x hx => ?_, ?_, hf.smooth, hf.inside, ?_⟩
  · have h1 := hdW x hx.2
    have h2 : η x = 1 := window_one hM hr₁ ((hM₀ x hx.2).trans hMM) (by linarith)
    have h3 : D x = newton ρ (x - y) - newton h x := rfl
    simp only [ψ₁, ψ₂]
    rw [h2, hχ1 x hx.1, h3, newton_density hr (by linarith)]
    ring
  · have h1 : ∀ᶠ x in 𝓝 y, ‖x - y‖ < min r₁ d := by
      have h2 : Continuous fun x : Space => ‖x - y‖ := (continuous_id.sub continuous_const).norm
      exact (h2.tendsto y).eventually_lt_const (by
        rw [sub_self, norm_zero]
        exact lt_min hr₁ hd)
    filter_upwards [h1] with x hx
    have h2 : η x = 0 := by
      change cap M (x - 0) * (1 - cap r₁ (x - y)) = 0
      rw [Chain.cap_one hr₁ (hx.le.trans (min_le_left _ _)), sub_self, mul_zero]
    have h3 : χ x = 0 := hχ0 x fun h3 => by
      have := hdW x (hTW h3)
      linarith [hx.trans_le (min_le_right r₁ d)]
    simp only [ψ₁, ψ₂, h2, h3, zero_mul, add_zero]
  · -- the energy
    have hE₂ := energy_bump hT hχ hχ0 hχr hB cD hD hD'
    have hE₂' : ∫ x, ‖fderiv ℝ ψ₂ x‖ ^ 2 ≤ τ ^ 2 * c := hE₂.trans_eq (by simp only [c]; ring)
    have i₁ := (integrable_energy c₁ k₁).const_mul (1 + τ)
    have i₂ := (integrable_energy c₂ k₂).const_mul (1 + τ⁻¹)
    have hpt (x : Space) : ‖fderiv ℝ (fun x => ψ₁ x + ψ₂ x) x‖ ^ 2 ≤
        (1 + τ) * ‖fderiv ℝ ψ₁ x‖ ^ 2 + (1 + τ⁻¹) * ‖fderiv ℝ ψ₂ x‖ ^ 2 := by
      have h1 : fderiv ℝ (fun x => ψ₁ x + ψ₂ x) x = fderiv ℝ ψ₁ x + fderiv ℝ ψ₂ x :=
        ((c₁.differentiable two_ne_zero x).hasFDerivAt.add
          (c₂.differentiable two_ne_zero x).hasFDerivAt).fderiv
      rw [h1]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      set X := ‖fderiv ℝ ψ₁ x‖
      set Y := ‖fderiv ℝ ψ₂ x‖
      have h2 : (1 + τ) * X ^ 2 + (1 + τ⁻¹) * Y ^ 2 - (X + Y) ^ 2 = τ⁻¹ * (τ * X - Y) ^ 2 := by
        field_simp
        ring
      have h3 : 0 ≤ τ⁻¹ * (τ * X - Y) ^ 2 := by positivity
      linarith
    have hE : ∫ x, ‖fderiv ℝ (fun x => ψ₁ x + ψ₂ x) x‖ ^ 2 ≤
        (1 + τ) * (4 * Real.pi * pair h h + ε) + (1 + τ⁻¹) * (τ ^ 2 * c) := by
      refine (integral_mono (integrable_energy (c₁.add c₂) (k₁.add k₂)) (i₁.fun_add i₂) hpt).trans ?_
      rw [integral_add i₁ i₂, integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hE₁ (by positivity))
        (mul_le_mul_of_nonneg_left hE₂' (by positivity))
    have hph : pair h h ≤ pair f f :=
      pair_blur_le cρ.continuous ρc (density_nonneg hr) (integral_density hr) hf.smooth hfc
    have hread : pair f k₀ = newton f y := by
      rw [pair, newton]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      by_cases h0 : f z = 0
      · rw [h0, zero_mul, zero_mul]
      · have h1 := hdW z (hf.inside (subset_closure h0))
        rw [newton_translate, newton_density hr₀ (by simp only [r₀]; linarith), norm_sub_rev]
    have hL := hopt f hf
    have hff : 0 ≤ pair f f := pair_nonneg hf.smooth hfc
    have hL2 : |pair f k₀ - pair f f| ≤ τ * (n + 1) := by
      refine abs_le_of_sq_le_sq (hL.trans ?_) (by positivity)
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left (hfn.trans ?_) (sq_nonneg _)
      change n ≤ (n + 1) ^ 2
      nlinarith
    have hL3 := (abs_le.mp hL2).1
    have hinv : (4 * Real.pi)⁻¹ ≤ 1 / 12 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith [Real.pi_gt_three]
    have hinv0 : 0 < (4 * Real.pi)⁻¹ := by positivity
    have e1 : (4 * Real.pi)⁻¹ * ((1 + τ) * (4 * Real.pi * pair h h + ε) + (1 + τ⁻¹) * (τ ^ 2 * c)) =
        (1 + τ) * pair h h + (4 * Real.pi)⁻¹ * ((1 + τ) * ε + (τ ^ 2 + τ) * c) := by
      field_simp
      ring
    have e2 : (4 * Real.pi)⁻¹ * ((1 + τ) * ε + (τ ^ 2 + τ) * c) ≤ ε / 2 + 2 * τ * c := by
      have h1 : 0 ≤ (1 + τ) * ε + (τ ^ 2 + τ) * c := by positivity
      refine (mul_le_mul_of_nonneg_right hinv h1).trans ?_
      have h2 : (1 + τ) * ε ≤ 2 * ε := by nlinarith
      have h3 : (τ ^ 2 + τ) * c ≤ 2 * τ * c := mul_le_mul_of_nonneg_right (by nlinarith) hc
      have h4 : 0 ≤ 2 * τ * c := by positivity
      linarith
    have e3 : (1 + τ) * pair h h ≤ pair f f + τ * n := by
      have h1 : (1 + τ) * pair h h ≤ (1 + τ) * pair f f :=
        mul_le_mul_of_nonneg_left hph (by positivity)
      have h2 : τ * pair f f ≤ τ * n := mul_le_mul_of_nonneg_left hfn hτ.le
      linarith
    refine (mul_le_mul_of_nonneg_left hE hinv0.le).trans ?_
    rw [e1, ← hread]
    change _ ≤ 2 * pair f k₀ - pair f f + ε
    linarith

/-- The lower half of the capacity formula for two closed coordinate boxes. -/
theorem dual_box {l u l' u' : Fin 3 → ℝ}
    (hB : {x : Space | ∀ k, l k ≤ x k ∧ x k ≤ u k} ⊆
      interior {x : Space | ∀ k, l' k ≤ x k ∧ x k ≤ u' k})
    (hy : y ∉ {x : Space | ∀ k, l' k ≤ x k ∧ x k ≤ u' k}) (hε : 0 < ε) :
    ∃ (ψ : Space → ℝ) (O : Set Space) (f : Space → ℝ), IsOpen O ∧
      {x : Space | ∀ k, l k ≤ x k ∧ x k ≤ u k} ⊆ O ∧ ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧
        y ∉ closure O ∧ (∀ x ∈ O, ψ x = ‖x - y‖⁻¹) ∧ (∀ᶠ x in 𝓝 y, ψ x = 0) ∧ ContDiff ℝ 2 f ∧
          tsupport f ⊆ interior {x : Space | ∀ k, l' k ≤ x k ∧ x k ≤ u' k} ∧
            (4 * Real.pi)⁻¹ * (∫ x, ‖fderiv ℝ ψ x‖ ^ 2) ≤
              2 * newton f y - (∫ x, f x * newton f x) + ε := by
  have hcl (l u : Fin 3 → ℝ) : IsClosed {x : Space | ∀ k, l k ≤ x k ∧ x k ≤ u k} := by
    simp only [ofPred_forall]
    have hk (k : Fin 3) : Continuous fun x : Space => x k :=
      (EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous
    exact isClosed_iInter fun k => (isClosed_le continuous_const (hk k)).inter
      (isClosed_le (hk k) continuous_const)
  have hbd (l u : Fin 3 → ℝ) : Bornology.IsBounded {x : Space | ∀ k, l k ≤ x k ∧ x k ≤ u k} := by
    refine isBounded_iff_forall_norm_le.mpr ⟨2 * ∑ k, (|l k| + |u k|), fun x hx =>
      Tensor.norm_le_of_apply (by positivity) fun k => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => |l k| + |u k|)
      (fun k _ => by positivity) (Finset.mem_univ k))
    rw [abs_le]
    constructor
    · linarith [(hx k).1, neg_abs_le (l k), abs_nonneg (u k)]
    · linarith [(hx k).2, le_abs_self (u k), abs_nonneg (l k)]
  exact dual_open (Metric.isCompact_of_isClosed_isBounded (hcl l u) (hbd l u)) hB isOpen_interior
    ((hbd l' u').subset interior_subset)
    (fun h => hy (closure_minimal interior_subset (hcl l' u') h)) hε

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end

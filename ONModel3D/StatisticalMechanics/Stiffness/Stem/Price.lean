module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Site
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Sphere
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exponential moments of the costs of the amplitudes in a Gibbs state. With
exponents below one at every site and for both colours, the logarithm of the
moment is at most a constant times the sum of the exponents. Costs above a high
level have a small exponential moment for each site, continuity/stem.md
sections 2 and 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open MeasureTheory
open Color (amplitude)
open Mark (Axes)
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {β θ : ℝ}

/-- Every unit vector is the first of two axes. -/
theorem exists_axes (hN : 2 ≤ N.val) {p : SpinSpace N} (hp : ‖p‖ = 1) : ∃ E : Axes N, E.p = p := by
  have h0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  have hf : 0 < Module.finrank ℝ (ℝ ∙ p)ᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (K := (ℝ ∙ p : Submodule ℝ (SpinSpace N)))
    rw [finrank_span_singleton h0, finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hf
  have hn : ‖(v : SpinSpace N)‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => hv (Subtype.ext h)
  refine ⟨⟨p, ‖(v : SpinSpace N)‖⁻¹ • v, hp, ?_, ?_⟩, rfl⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property,
      mul_zero]

theorem amplitude_unit {p : SpinSpace N} (hp : ‖p‖ = 1) (σ : SpinConfiguration N) (x : Site) :
    amplitude p σ x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨abs_nonneg _, (abs_real_inner_le_norm _ _).trans_eq ?_⟩
  rw [hp, norm_eq_of_mem_sphere, one_mul]

theorem toll_unit {p : SpinSpace N} (hp : ‖p‖ = 1) (σ : SpinConfiguration N) (x : Site) :
    0 ≤ toll (amplitude p σ) x :=
  neg_nonneg.mpr (Real.log_nonpos (amplitude_unit hp σ x).1 (amplitude_unit hp σ x).2)

/-- The cost of the coordinate of one spin. -/
def cost (p : SpinSpace N) (v : Spin N) : ℝ := -Real.log |⟪p, v.val⟫_ℝ|

theorem measurable_cost (p : SpinSpace N) : Measurable (cost p) :=
  (Real.measurable_log.comp ((continuous_const.inner continuous_subtypeVal).abs).measurable).neg

theorem toll_eq (p : SpinSpace N) (σ : SpinConfiguration N) (x : Site) :
    toll (amplitude p σ) x = cost p (σ x) := rfl

theorem measurable_toll (p : SpinSpace N) (x : Site) :
    Measurable fun σ : SpinConfiguration N => toll (amplitude p σ) x :=
  (measurable_cost p).comp (measurable_pi_apply x)

private theorem exp_mul_le {L t y : ℝ} (hL : 0 < L) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Real.exp (t * y) ≤ Real.exp (t * Real.log L) * (t / L) * Real.exp y +
      Real.exp (t * Real.log L) * (1 - t) := by
  have h := convexOn_exp.2 (Set.mem_univ (y - Real.log L)) (Set.mem_univ 0) ht.1
    (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have h1 := mul_le_mul_of_nonneg_left h (Real.exp_pos (t * Real.log L)).le
  rw [← Real.exp_add] at h1
  refine (le_of_eq (congrArg Real.exp (by ring))).trans (h1.trans_eq ?_)
  rw [Real.exp_sub, Real.exp_log hL]
  ring

/-- The conditional exponential moment of the costs at one site. -/
theorem exists_site_price (N : ℕ+) (hβ : 0 ≤ β) (h0 : 0 < θ) (h1 : θ < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (E : Axes N) (σ : SpinConfiguration N) (x : Site) (A B : ℝ), A ∈ Set.Icc 0 θ →
      B ∈ Set.Icc 0 θ → ∫⁻ τ, ENNReal.ofReal (Real.exp (A * cost E.p (τ x) + B * cost E.q (τ x)))
        ∂(updateLaw β {x} σ).toMeasure ≤ ENNReal.ofReal (Real.exp (C * (A + B))) := by
  obtain ⟨K, hK, h⟩ := exists_price N h0.le h1
  let L := Real.exp (12 * β) * K
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hK
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hl := Real.log_nonneg hL
  refine ⟨Real.log L / θ, div_nonneg hl h0.le, fun E σ x A B hA hB => ?_⟩
  let t := max A B / θ
  have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg (hA.1.trans (le_max_left _ _)) h0.le,
    (div_le_one h0).mpr (max_le hA.2 hB.2)⟩
  have hc (p : SpinSpace N) (hp : ‖p‖ = 1) (v : Spin N) : 0 ≤ cost p v := toll_unit hp (fun _ => v) 0
  let φ (v : Spin N) := θ * (cost E.p v + cost E.q v)
  have hφ : Measurable φ := ((measurable_cost _).add (measurable_cost _)).const_mul _
  let c := Real.exp (t * Real.log L)
  have hp (v : Spin N) : Real.exp (A * cost E.p v + B * cost E.q v) ≤
      c * (t / L) * Real.exp (φ v) + c * (1 - t) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (exp_mul_le hL0 ht)
    have h2 := mul_le_mul_of_nonneg_right (le_max_left A B) (hc _ E.norm_p v)
    have h3 := mul_le_mul_of_nonneg_right (le_max_right A B) (hc _ E.norm_q v)
    have h4 : t * φ v = max A B * (cost E.p v + cost E.q v) := by
      simp only [t, φ]
      field_simp
    rw [h4]
    linarith only [h2, h3]
  have h5 : ∫⁻ τ, ENNReal.ofReal (Real.exp (φ (τ x))) ∂(updateLaw β {x} σ).toMeasure ≤
      ENNReal.ofReal L := by
    refine (lintegral_site_le hβ x σ hφ.exp.ennreal_ofReal).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_right (h E) _
  have h1t := sub_nonneg.mpr ht.2
  have hm : Measurable fun τ : SpinConfiguration N => ENNReal.ofReal (Real.exp (φ (τ x))) :=
    hφ.exp.ennreal_ofReal.comp (measurable_pi_apply x)
  calc _ ≤ ∫⁻ τ, (ENNReal.ofReal (c * (t / L)) * ENNReal.ofReal (Real.exp (φ (τ x))) +
        ENNReal.ofReal (c * (1 - t))) ∂(updateLaw β {x} σ).toMeasure := by
        refine lintegral_mono fun τ => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (div_nonneg ht.1 hL0.le)),
          ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (Real.exp_pos _).le
            (div_nonneg ht.1 hL0.le)) (Real.exp_pos _).le) (mul_nonneg (Real.exp_pos _).le h1t)]
        exact ENNReal.ofReal_le_ofReal (hp _)
    _ ≤ ENNReal.ofReal (c * (t / L)) * ENNReal.ofReal L + ENNReal.ofReal (c * (1 - t)) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hm, lintegral_const,
          measure_univ, mul_one]
        exact add_le_add (mul_le_mul_right h5 _) le_rfl
    _ = ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (div_nonneg ht.1 hL0.le)),
          ← ENNReal.ofReal_add (by have := ht.1; positivity) (mul_nonneg (Real.exp_pos _).le h1t)]
        congr 1
        field_simp
        ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have h6 : max A B ≤ A + B := max_le (le_add_of_nonneg_right hB.1) (le_add_of_nonneg_left hA.1)
        rw [show t * Real.log L = Real.log L / θ * max A B by simp only [t]; ring]
        exact mul_le_mul_of_nonneg_left h6 (div_nonneg hl h0.le)

/-- The exponential moment of the costs of both colours at distinct sites. -/
theorem exists_exponential (N : ℕ+) (hβ : 0 ≤ β) (h0 : 0 < θ) (h1 : θ < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ν : ProbabilityMeasure (SpinConfiguration N)), IsGibbsState β ν → ∀ (E : Axes N)
      (S : Finset Site) (A B : Site → ℝ), (∀ x ∈ S, A x ∈ Set.Icc 0 θ) →
        (∀ x ∈ S, B x ∈ Set.Icc 0 θ) →
          ∫⁻ σ, ENNReal.ofReal (Real.exp (∑ x ∈ S, (A x * toll (amplitude E.p σ) x +
            B x * toll (amplitude E.q σ) x))) ∂ν.toMeasure ≤
              ENNReal.ofReal (Real.exp (C * ∑ x ∈ S, (A x + B x))) := by
  obtain ⟨C, hC, h⟩ := exists_site_price N hβ h0 h1
  refine ⟨C, hC, fun ν hν E S A B hA hB => ?_⟩
  have hp := lintegral_prod_le hν S
    (f := fun x v => ENNReal.ofReal (Real.exp (A x * cost E.p v + B x * cost E.q v)))
    (κ := fun x => ENNReal.ofReal (Real.exp (C * (A x + B x))))
    (fun x => (((measurable_cost _).const_mul _).add
      ((measurable_cost _).const_mul _)).exp.ennreal_ofReal)
    fun x hx σ => h E σ x _ _ (hA x hx) (hB x hx)
  simp only [toll_eq, Finset.mul_sum, Real.exp_sum]
  simpa only [ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le] using hp

/-- The part of the costs above a high level has a small exponential moment. -/
theorem exists_excess (hN : 2 ≤ N.val) (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (ν : ProbabilityMeasure (SpinConfiguration N)), IsGibbsState β ν → ∀ p : SpinSpace N,
      ‖p‖ = 1 → ∀ S : Finset Site, ∫⁻ σ, ENNReal.ofReal (Real.exp (∑ x ∈ S,
        1 / 2 * max (toll (amplitude p σ) x - K) 0)) ∂ν.toMeasure ≤
          ENNReal.ofReal (Real.exp (δ * S.card)) := by
  obtain ⟨C, hC, h⟩ := exists_site_price N hβ (θ := 1/2) (by norm_num) (by norm_num)
  let M := Real.exp (C * (1/2))
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  let K := 2 * Real.log (M / min δ 1)
  have hd : 0 < min δ 1 := lt_min hδ one_pos
  have hq : 1 ≤ M / min δ 1 := (one_le_div hd).mpr ((min_le_right _ _).trans hM)
  have hK : 0 ≤ K := mul_nonneg zero_le_two (Real.log_nonneg hq)
  have hKe : Real.exp (-(K/2)) * M = min δ 1 := by
    rw [show -(K/2) = -Real.log (M / min δ 1) by simp only [K]; ring, Real.exp_neg,
      Real.exp_log (zero_lt_one.trans_le hq)]
    have := (zero_lt_one.trans_le hM).ne'
    field_simp
  refine ⟨K, hK, fun ν hν p hp S => ?_⟩
  obtain ⟨E, rfl⟩ := exists_axes hN hp
  have hs (σ : SpinConfiguration N) (x : Site) :
      ∫⁻ τ, ENNReal.ofReal (Real.exp (1 / 2 * max (cost E.p (τ x) - K) 0))
        ∂(updateLaw β {x} σ).toMeasure ≤ ENNReal.ofReal (Real.exp δ) := by
    have h1 := h E σ x (1/2) 0 ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩
    simp only [zero_mul, add_zero] at h1
    have h2 (y : ℝ) (hy : 0 ≤ y) : Real.exp (1 / 2 * max (y - K) 0) ≤
        1 + Real.exp (-(K/2)) * Real.exp (1 / 2 * y) := by
      rw [← Real.exp_add]
      rcases le_total (y - K) 0 with h3 | h3
      · rw [max_eq_right h3, mul_zero, Real.exp_zero]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [max_eq_left h3]
        refine le_trans (le_of_eq (congrArg Real.exp (by ring))) (le_add_of_nonneg_left zero_le_one)
    have hm : Measurable fun τ : SpinConfiguration N =>
        ENNReal.ofReal (Real.exp (1 / 2 * cost E.p (τ x))) :=
      (((measurable_cost E.p).comp (measurable_pi_apply x)).const_mul _).exp.ennreal_ofReal
    calc _ ≤ ∫⁻ τ, (1 + ENNReal.ofReal (Real.exp (-(K/2))) *
          ENNReal.ofReal (Real.exp (1 / 2 * cost E.p (τ x)))) ∂(updateLaw β {x} σ).toMeasure := by
          refine lintegral_mono fun τ => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (by positivity)]
          exact ENNReal.ofReal_le_ofReal (h2 _ (toll_unit E.norm_p τ x))
      _ ≤ 1 + ENNReal.ofReal (Real.exp (-(K/2))) * ENNReal.ofReal M := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul _ hm, lintegral_const,
            measure_univ, mul_one]
          exact add_le_add le_rfl (mul_le_mul_right h1 _)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hKe, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one hd.le]
          refine ENNReal.ofReal_le_ofReal ?_
          linarith only [Real.add_one_le_exp δ, min_le_left δ 1]
  have hp := lintegral_prod_le hν S
    (f := fun _ v => ENNReal.ofReal (Real.exp (1 / 2 * max (cost E.p v - K) 0)))
    (κ := fun _ => ENNReal.ofReal (Real.exp δ))
    (fun _ => (((measurable_cost E.p).sub_const K).max measurable_const |>.const_mul _).exp.ennreal_ofReal)
    fun x _ σ => hs σ x
  rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul,
    mul_comm (S.card : ℝ)] at hp
  simp only [toll_eq, Real.exp_sum]
  simpa only [ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le] using hp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end

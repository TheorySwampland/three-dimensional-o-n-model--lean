module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Environment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The expected overlap of two copies which share their random amplitudes.
A sub-Gaussian bound for the sums of the signed amplitudes makes a nonpositive
overlap exponentially unlikely, continuity/scalar-variance/projection.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)

variable {A : Type*} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
  {a : A → Site → ℝ} {β η h C : ℝ} {U : Finset Site}

/-- The inverse-distance energy of a finite set. -/
def rows (U : Finset Site) : ℝ := ∑ u ∈ U, ∑ v ∈ U, (1 + dist u v)⁻¹

/-- Random amplitudes in the unit interval whose signed sums, centered at `h`,
are sub-Gaussian with the inverse-distance energy. -/
structure IsSignal (P : Measure A) (a : A → Site → ℝ) (β η h C : ℝ) : Prop where
  measurable : ∀ x, Measurable fun ω => a ω x
  range : ∀ ω x, a ω x ∈ Set.Icc (0:ℝ) 1
  moment : ∀ (U : Finset Site) (t : ℝ),
    (∫ ω, ∫ τ, Real.exp (t * excess (a ω) U h τ) ∂(law β η (a ω)).toMeasure ∂P) ≤
      Real.exp (C * t^2 * rows U)

theorem rows_pos (hU : U.Nonempty) : 0 < rows U :=
  Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ => inv_pos.mpr
    (add_pos_of_pos_of_nonneg one_pos dist_nonneg)) hU) hU

omit [IsProbabilityMeasure P] in
theorem IsSignal.measurable_bond (hs : IsSignal P a β η h C) (e : LatticeBond) :
    Measurable fun ω => bond β (a ω) e :=
  ((hs.measurable _).mul (hs.measurable _)).const_mul _

omit [IsProbabilityMeasure P] in
theorem IsSignal.measurable_site (hs : IsSignal P a β η h C) (x : Site) :
    Measurable fun ω => site η (a ω) x := (hs.measurable x).const_mul _

omit [IsProbabilityMeasure P] in
theorem IsSignal.measurable_plus (hs : IsSignal P a β η h C) (Λ : Finset Site)
    {F : A → (Site → Bool) → ℝ} (hF : ∀ τ, Measurable fun ω => F ω τ) :
    Measurable fun ω => plus Λ (bond β (a ω)) (site η (a ω)) (F ω) :=
  Finset.measurable_sum _ fun b _ =>
    (hF _).mul (measurable_chance hs.measurable_bond hs.measurable_site Λ _ b)

omit [IsProbabilityMeasure P] in
theorem IsSignal.measurable_law (hs : IsSignal P a β η h C) (hβ : 0 ≤ β)
    {F : A → (Site → Bool) → ℝ} (hF : ∀ τ, Measurable fun ω => F ω τ)
    (hc : ∀ ω, Continuous (F ω)) :
    Measurable fun ω => ∫ τ, F ω τ ∂(law β η (a ω)).toMeasure :=
  measurable_of_tendsto_metrizable (fun n => hs.measurable_plus (box n) hF)
    (tendsto_pi_nhds.mpr fun ω => (tendsto_plus (bond_nonneg hβ fun x => (hs.range ω x).1)
      _ (hc ω)).comp tendsto_box)

omit [IsProbabilityMeasure P] in
theorem IsSignal.measurable_excess (hs : IsSignal P a β η h C) (U : Finset Site) (t : ℝ)
    (τ : Site → Bool) : Measurable fun ω => Real.exp (t * excess (a ω) U h τ) :=
  Real.measurable_exp.comp (Measurable.const_mul
    (Finset.measurable_sum _ fun x _ => ((hs.measurable x).mul_const _).sub_const _) _)

omit [IsProbabilityMeasure P] in
theorem IsSignal.measurable_overlap (hs : IsSignal P a β η h C) (Λ U : Finset Site) :
    Measurable fun ω => overlap Λ (bond β (a ω)) (site η (a ω)) U (a ω) := by
  refine Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun c _ => ?_
  refine Measurable.mul (Measurable.ite (measurableSet_le (Finset.measurable_sum _ fun x _ => ?_)
    measurable_const) measurable_const measurable_const) ?_
  · exact ((hs.measurable x).mul_const _).mul ((hs.measurable x).mul_const _)
  · exact (measurable_chance hs.measurable_bond hs.measurable_site Λ _ b).mul
      (measurable_chance hs.measurable_bond hs.measurable_site Λ _ c)

theorem overlap_le_one (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ)
    (U : Finset Site) (a : Site → ℝ) : overlap Λ J g U a ≤ 1 := by
  refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => mul_le_of_le_one_left
    (mul_nonneg (chance_pos _ _ _ _ b).le (chance_pos _ _ _ _ c).le) ?_).trans_eq ?_
  · split <;> norm_num
  · rw [← Finset.sum_mul_sum, sum_chance, one_mul]

theorem exp_excess_mem {a : Site → ℝ} (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1) (U : Finset Site)
    (h t : ℝ) (τ : Site → Bool) :
    Real.exp (t * excess a U h τ) ∈ Set.Icc 0 (Real.exp (|t| * (U.card * (1 + |h|)))) := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_excess_le ha U h τ) (abs_nonneg _)

private theorem integral_mem {μ : ProbabilityMeasure (Site → Bool)} {F : (Site → Bool) → ℝ}
    {B : ℝ} (hc : Continuous F) (h : ∀ τ, F τ ∈ Set.Icc 0 B) :
    (∫ τ, F τ ∂μ.toMeasure) ∈ Set.Icc 0 B := by
  refine ⟨integral_nonneg fun τ => (h τ).1, ?_⟩
  refine (integral_mono (integral_test μ hc) (integrable_const B) fun τ => (h τ).2).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

private theorem sq_integral_le {μ : ProbabilityMeasure (Site → Bool)} {F : (Site → Bool) → ℝ}
    (hc : Continuous F) : (∫ τ, F τ ∂μ.toMeasure)^2 ≤ ∫ τ, F τ ^ 2 ∂μ.toMeasure := by
  let m := ∫ τ, F τ ∂μ.toMeasure
  have h : 0 ≤ ∫ τ, (F τ - m)^2 ∂μ.toMeasure := integral_nonneg fun _ => sq_nonneg _
  have he : (∫ τ, (F τ - m)^2 ∂μ.toMeasure) = (∫ τ, F τ ^ 2 ∂μ.toMeasure) - m^2 := by
    have h1 : Integrable (fun τ => F τ ^ 2) μ.toMeasure := integral_test μ (hc.pow 2)
    have h2 : Integrable (fun τ => 2*m * F τ) μ.toMeasure := (integral_test μ hc).const_mul (2*m)
    calc
      _ = ∫ τ, F τ ^ 2 - 2*m * F τ + m^2 ∂μ.toMeasure :=
        integral_congr_ae (ae_of_all _ fun τ => by ring)
      _ = _ := by
        have h3 : Integrable (fun τ => F τ ^ 2 - 2*m * F τ) μ.toMeasure := h1.sub h2
        rw [integral_add h3 (integrable_const _), integral_sub h1 h2,
          integral_const_mul, integral_const, probReal_univ, one_smul]
        change _ - 2*m*m + m^2 = _
        ring
  rw [he] at h
  linarith only [h]

/-- The conditional mean is rarely below half of the mean. -/
theorem IsSignal.mean_le (hs : IsSignal P a β η h C) (hβ : 0 ≤ β) (U : Finset Site) {t : ℝ}
    (ht : 0 ≤ t) :
    (∫ ω, (if meanSum β η (a ω) U h ≤ -(U.card * (h/2)) then (1:ℝ) else 0) ∂P) ≤
      Real.exp (-(t * (U.card * (h/2))) + C * t^2 * rows U) := by
  let F (ω : A) := ∫ τ, Real.exp (-t * excess (a ω) U h τ) ∂(law β η (a ω)).toMeasure
  have hc (ω : A) : Continuous fun τ => Real.exp (-t * excess (a ω) U h τ) :=
    (continuous_const.mul (continuous_excess _ U h)).rexp
  have hb (ω : A) := integral_mem (μ := law β η (a ω)) (hc ω)
    (exp_excess_mem (hs.range ω) U h (-t))
  have hi : Integrable F P := Integrable.of_bound
    (hs.measurable_law hβ (hs.measurable_excess U (-t)) hc).aestronglyMeasurable _
    (ae_of_all _ fun ω => (abs_of_nonneg (hb ω).1).trans_le (hb ω).2)
  have hle (ω : A) : (if meanSum β η (a ω) U h ≤ -(U.card * (h/2)) then (1:ℝ) else 0) ≤
      Real.exp (-(t * (U.card * (h/2)))) * F ω := by
    split
    next hm =>
      have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (μ := (law β η (a ω)).toMeasure) (f := fun τ => -t * excess (a ω) U h τ)
        (ae_of_all _ fun _ => Set.mem_univ _)
        (integral_test _ (continuous_const.mul (continuous_excess _ U h))) (integral_test _ (hc ω))
      rw [integral_const_mul] at hj
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le)
      rw [← Real.exp_add]
      refine Real.one_le_exp_iff.mpr ?_
      change 0 ≤ -(t * (U.card * (h/2))) + -t * meanSum β η (a ω) U h
      linarith only [mul_le_mul_of_nonneg_left hm ht]
    next => exact mul_nonneg (Real.exp_pos _).le (hb ω).1
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) (hi.const_mul _)
    (ae_of_all _ hle)).trans ?_
  · split <;> norm_num
  · rw [integral_const_mul, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := hs.moment U (-t)
    rwa [neg_sq] at this

/-- The two conditional exponential moments in a growing region. -/
theorem IsSignal.pair_limit (hs : IsSignal P a β η h C) (hβ : 0 ≤ β) (U : Finset Site) (s : ℝ) :
    ∃ m : ℝ, m ≤ Real.exp (16 * C * s^2 * rows U) ∧
      Tendsto (fun n => ∫ ω, plus (box n) (bond β (a ω)) (site η (a ω))
          (fun τ => Real.exp (2*s * excess (a ω) U h τ)) *
        plus (box n) (bond β (a ω)) (site η (a ω))
          (fun τ => Real.exp (-(2*s) * excess (a ω) U h τ)) ∂P) atTop (𝓝 m) := by
  let F (t : ℝ) (ω : A) (τ : Site → Bool) := Real.exp (t * excess (a ω) U h τ)
  let G (t : ℝ) (ω : A) := ∫ τ, F t ω τ ∂(law β η (a ω)).toMeasure
  let B (t : ℝ) := Real.exp (|t| * (U.card * (1 + |h|)))
  have hc (t : ℝ) (ω : A) : Continuous (F t ω) :=
    (continuous_const.mul (continuous_excess _ U h)).rexp
  have hF (t : ℝ) (ω : A) (τ : Site → Bool) : F t ω τ ∈ Set.Icc 0 (B t) :=
    exp_excess_mem (hs.range ω) U h t τ
  have hG (t : ℝ) (ω : A) : G t ω ∈ Set.Icc 0 (B t) := integral_mem (hc t ω) (hF t ω)
  have hm (t : ℝ) : Measurable (G t) := hs.measurable_law hβ (hs.measurable_excess U t) (hc t)
  have hp (t : ℝ) (n : ℕ) (ω : A) :
      plus (box n) (bond β (a ω)) (site η (a ω)) (F t ω) ∈ Set.Icc 0 (B t) :=
    ⟨average_nonneg (fun b => (chance_pos _ _ _ _ b).le) fun b => (hF t ω _).1,
      (average_mono (fun b => (chance_pos _ _ _ _ b).le) fun b => (hF t ω _).2).trans_eq
        (average_const (sum_chance _ _ _ _) _)⟩
  have hi (t : ℝ) : Integrable (G t) P := Integrable.of_bound (hm t).aestronglyMeasurable (B t)
    (ae_of_all _ fun ω => (abs_of_nonneg (hG t ω).1).trans_le (hG t ω).2)
  refine ⟨∫ ω, G (2*s) ω * G (-(2*s)) ω ∂P, ?_, ?_⟩
  · have hsq (t : ℝ) (ω : A) : G t ω ^ 2 ≤ G (2*t) ω := by
      refine (sq_integral_le (hc t ω)).trans_eq (integral_congr_ae (ae_of_all _ fun τ => ?_))
      change Real.exp _ ^ 2 = Real.exp _
      rw [← Real.exp_natCast_mul]
      exact congrArg Real.exp (by push_cast; ring)
    have hle (ω : A) : G (2*s) ω * G (-(2*s)) ω ≤ (G (4*s) ω + G (-(4*s)) ω) / 2 := by
      have h1 := hsq (2*s) ω
      have h2 := hsq (-(2*s)) ω
      rw [show 2*(2*s) = 4*s by ring] at h1
      rw [show 2*(-(2*s)) = -(4*s) by ring] at h2
      linarith only [h1, h2, sq_nonneg (G (2*s) ω - G (-(2*s)) ω)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg (hG _ ω).1 (hG _ ω).1)
      (((hi _).add (hi _)).div_const 2) (ae_of_all _ hle)).trans ?_
    rw [integral_div, integral_add' (hi _) (hi _)]
    have h1 := hs.moment U (4*s)
    have h2 := hs.moment U (-(4*s))
    rw [show C * (4*s)^2 * rows U = 16 * C * s^2 * rows U by ring] at h1
    rw [show C * (-(4*s))^2 * rows U = 16 * C * s^2 * rows U by ring] at h2
    change ((∫ ω, G (4*s) ω ∂P) + ∫ ω, G (-(4*s)) ω ∂P) / 2 ≤ _
    linarith only [h1, h2]
  · refine tendsto_integral_of_dominated_convergence (fun _ => B (2*s) * B (-(2*s)))
      (fun n => ((hs.measurable_plus _ (hs.measurable_excess U _)).mul
        (hs.measurable_plus _ (hs.measurable_excess U _))).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (hp _ n ω).1 (hp _ n ω).1)]
      exact mul_le_mul (hp _ n ω).2 (hp _ n ω).2 (hp _ n ω).1 (Real.exp_pos _).le
    · have hJ := bond_nonneg hβ fun x => (hs.range ω x).1
      exact ((tendsto_plus hJ _ (hc (2*s) ω)).comp tendsto_box).mul
        ((tendsto_plus hJ _ (hc (-(2*s)) ω)).comp tendsto_box)

/-- Two copies sharing the amplitudes rarely have a nonpositive overlap. -/
theorem IsSignal.expected_overlap_le (hs : IsSignal P a β η h C) (hβ : 0 ≤ β) (hh : h ∈ Set.Ioc (0:ℝ) 1)
    (hC : 0 < C) (hU : U.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ ω, overlap (box n) (bond β (a ω)) (site η (a ω)) U (a ω) ∂P) ≤
      2 * Real.exp (-(h^4 / (1024*C)) * (U.card:ℝ)^2 / rows U) + ε := by
  have hD := rows_pos hU
  have hn : (0:ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
  have hh0 := hh.1
  let c := h^4 / (1024*C)
  let t := U.card * h / (4 * C * rows U)
  let s := U.card * h^2 / (128 * C * rows U)
  have ht : 0 ≤ t := by unfold t; positivity
  have hs' : 0 ≤ s := by unfold s; positivity
  have h1 : Real.exp (-(t * (U.card * (h/2))) + C * t^2 * rows U) ≤
      Real.exp (-c * (U.card:ℝ)^2 / rows U) := by
    refine Real.exp_le_exp.mpr ?_
    have he : -(t * (U.card * (h/2))) + C * t^2 * rows U =
        -(h^2 / (16*C)) * (U.card:ℝ)^2 / rows U := by
      unfold t
      field_simp
      ring
    rw [he]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg ?_)
      (sq_nonneg _)) hD.le
    unfold c
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : h^4 ≤ h^2 := pow_le_pow_of_le_one hh0.le hh.2 (by norm_num)
    nlinarith only [this, hC, mul_le_mul_of_nonneg_right this hC.le, mul_nonneg (sq_nonneg h) hC.le]
  have h2 : Real.exp (-(s * (U.card * (h/2)^2))) * Real.exp (16 * C * s^2 * rows U) =
      Real.exp (-c * (U.card:ℝ)^2 / rows U) := by
    rw [← Real.exp_add]
    refine congrArg Real.exp ?_
    unfold s c
    field_simp
    ring
  obtain ⟨m, hm, hlim⟩ := hs.pair_limit hβ U s
  have hlim' := hlim.const_mul (Real.exp (-(s * (U.card * (h/2)^2))))
  have hb : Real.exp (-(s * (U.card * (h/2)^2))) * m ≤ Real.exp (-c * (U.card:ℝ)^2 / rows U) :=
    (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans_eq h2
  filter_upwards [hlim'.eventually_le_const (lt_add_of_pos_right _ hε)] with n hn'
  let Q (ω : A) := plus (box n) (bond β (a ω)) (site η (a ω))
      (fun τ => Real.exp (2*s * excess (a ω) U h τ)) *
    plus (box n) (bond β (a ω)) (site η (a ω))
      (fun τ => Real.exp (-(2*s) * excess (a ω) U h τ))
  have hle (ω : A) := overlap_le (η := η) hβ (hs.range ω) hh0.le hs' hU (box n)
  have hb1 (t : ℝ) (ω : A) : plus (box n) (bond β (a ω)) (site η (a ω))
      (fun τ => Real.exp (t * excess (a ω) U h τ)) ∈
        Set.Icc 0 (Real.exp (|t| * (U.card * (1 + |h|)))) :=
    ⟨average_nonneg (fun b => (chance_pos _ _ _ _ b).le) fun b => (Real.exp_pos _).le,
      (average_mono (fun b => (chance_pos _ _ _ _ b).le) fun b =>
        (exp_excess_mem (hs.range ω) U h t _).2).trans_eq
          (average_const (sum_chance _ _ _ _) _)⟩
  have hQ : Integrable Q P := Integrable.of_bound
    ((hs.measurable_plus _ (hs.measurable_excess U _)).mul
      (hs.measurable_plus _ (hs.measurable_excess U _))).aestronglyMeasurable
    (Real.exp (|2*s| * (U.card * (1 + |h|))) * Real.exp (|-(2*s)| * (U.card * (1 + |h|))))
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (mul_nonneg (hb1 _ ω).1 (hb1 _ ω).1)]
      exact mul_le_mul (hb1 _ ω).2 (hb1 _ ω).2 (hb1 _ ω).1 (Real.exp_pos _).le)
  have hmean : Measurable fun ω => meanSum β η (a ω) U h :=
    hs.measurable_law hβ (fun τ => Finset.measurable_sum _ fun x _ =>
      ((hs.measurable x).mul_const _).sub_const _) fun ω => continuous_excess _ U h
  have hI : Integrable (fun ω => if meanSum β η (a ω) U h ≤ -(U.card * (h/2)) then (1:ℝ) else 0)
      P := Integrable.of_bound (Measurable.ite (measurableSet_le hmean measurable_const)
    measurable_const measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by split <;> norm_num)
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => overlap_nonneg _ _ _ _ _)
    (hI.add (hQ.const_mul _)) (ae_of_all _ hle)).trans ?_
  change (∫ ω, (if meanSum β η (a ω) U h ≤ -(U.card * (h/2)) then (1:ℝ) else 0) +
    Real.exp (-(s * (U.card * (h/2)^2))) * Q ω ∂P) ≤ _
  rw [integral_add hI (hQ.const_mul _), integral_const_mul]
  have h3 := (hs.mean_le hβ U ht).trans h1
  linarith only [h3, hn', hb]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end

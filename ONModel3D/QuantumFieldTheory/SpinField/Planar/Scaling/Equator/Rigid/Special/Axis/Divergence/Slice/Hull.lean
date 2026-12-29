module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Gauss
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.RCLike.Extend
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! A real functional that is bounded on all phases of finitely many signals
is bounded on every noise average of a compact table function, with the
volume of the table as the only price. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace ComplexConjugate

variable {κ X : Type*} [Fintype κ] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : κ → X → ℝ} {g : (κ → ℝ) → ℝ} {A R m : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem riesz (L : Lp ℂ 2 μ →L[ℝ] ℝ) : ∃ u : Lp ℂ 2 μ, ∀ v, L v = (⟪u,v⟫_ℂ).re := by
  let L' : StrongDual ℂ (Lp ℂ 2 μ) := StrongDual.extendRCLike (𝕜 := ℂ) L
  refine ⟨(InnerProductSpace.toDual ℂ _).symm L',fun v => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) L v).symm

private theorem table_integral (hg : Measurable g) (hA : ∀ y, |g y| ≤ A)
    (hR : ∀ y, g y ≠ 0 → ∀ u, |y u| ≤ R) (hR' : 0 ≤ R) :
    Integrable g ∧ (∫ y, |g y|) ≤ A*(2*R)^Fintype.card κ := by
  let B : Set (κ → ℝ) := Set.Icc (fun _ => -R) (fun _ => R)
  have hA' : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hv : volume B = ENNReal.ofReal ((2*R)^Fintype.card κ) := by
    rw [Real.volume_Icc_pi,Finset.prod_const,Finset.card_univ,ENNReal.ofReal_pow (by positivity)]
    congr 2
    ring
  have hb (y : κ → ℝ) : |g y| ≤ B.indicator (fun _ => A) y := by
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]; exact hA y
    · rw [Set.indicator_of_notMem hy]
      by_contra! h
      exact hy ⟨fun u => (abs_le.mp (hR y (abs_pos.mp h) u)).1,fun u => (abs_le.mp (hR y (abs_pos.mp h) u)).2⟩
  have hi : Integrable (B.indicator fun _ : κ → ℝ => A) := by
    refine (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const ?_)
    rw [hv]
    exact ENNReal.ofReal_ne_top
  have hi' : Integrable g := hi.mono' hg.aestronglyMeasurable (.of_forall hb)
  refine ⟨hi',(integral_mono hi'.abs hi hb).trans_eq ?_⟩
  rw [integral_indicator measurableSet_Icc,setIntegral_const,measureReal_def,hv,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_comm]

theorem hull (hS : ∀ u, Measurable (S u)) (L : Lp ℂ 2 μ →L[ℝ] ℝ) (hm₀ : 0 ≤ m)
    (hm : ∀ (θ : κ → ℝ) (α : ℝ) (v : Lp ℂ 2 μ),
      (⇑v =ᵐ[μ] fun w => Complex.exp (Complex.I * (α + ∑ u, θ u * S u w : ℝ))) → |L v| ≤ m)
    (hg : Measurable g) (hA : ∀ y, |g y| ≤ A) (hR : ∀ y, g y ≠ 0 → ∀ u, |y u| ≤ R) (hR' : 0 ≤ R)
    {v : Lp ℂ 2 μ}
    (hv : ⇑v =ᵐ[μ] fun w => ((∫ ξ, g (fun u => S u w + ξ u) ∂normal κ : ℝ) : ℂ)) :
    |L v| ≤ A*(2*R)^Fintype.card κ * m := by
  obtain ⟨u,hu⟩ := riesz L
  obtain ⟨hi,hb⟩ := table_integral hg hA hR hR'
  have hu₁ : Integrable u μ := (Lp.memLp u).integrable one_le_two
  let τ := (volume : Measure (κ → ℝ)).prod (normal κ)
  let F (w : X) (z : (κ → ℝ) × (κ → ℝ)) : ℂ := conj (u w) * ((g z.1 * unit κ : ℝ) *
    Complex.exp (Complex.I * (∑ i, z.2 i * (z.1 i - S i w) : ℝ)))
  have hF : Integrable (Function.uncurry F) (μ.prod τ) := by
    have hh : Integrable (fun q : X × ((κ → ℝ) × (κ → ℝ)) => ‖u q.1‖ * (|g q.2.1| * 1)) (μ.prod τ) :=
      hu₁.norm.mul_prod (hi.abs.mul_prod (integrable_const (1:ℝ)))
    refine hh.mono' ?_ (.of_forall fun q => ?_)
    · refine ((Complex.continuous_conj.comp_aestronglyMeasurable
        ((Lp.stronglyMeasurable u).comp_measurable measurable_fst).aestronglyMeasurable)).mul ?_
      have h₁ : Measurable fun q : X × ((κ → ℝ) × (κ → ℝ)) => ((g q.2.1 * unit κ : ℝ) : ℂ) := by fun_prop
      have h₂ : Measurable fun q : X × ((κ → ℝ) × (κ → ℝ)) =>
          Complex.exp (Complex.I * (∑ i, q.2.2 i * (q.2.1 i - S i q.1) : ℝ)) := by fun_prop
      exact (h₁.mul h₂).aestronglyMeasurable
    · change ‖conj (u q.1) * (_ * _)‖ ≤ _
      rw [norm_mul,norm_mul,Complex.norm_exp_I_mul_ofReal,RCLike.norm_conj,Complex.norm_real,
        Real.norm_eq_abs,abs_mul,abs_of_nonneg (unit_bound (κ := κ)).1]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _) (unit_bound (κ := κ)).2
  have hsec (w : X) : (∫ z, F w z ∂τ) = conj (u w) * (∫ ξ, g (fun i => S i w + ξ i) ∂normal κ : ℝ) := by
    let P (z : (κ → ℝ) × (κ → ℝ)) : ℂ := (g z.1 * unit κ : ℝ) *
      Complex.exp (Complex.I * (∑ i, z.2 i * (z.1 i - S i w) : ℝ))
    have hP : Integrable P τ := by
      have hh : Integrable (fun z : (κ → ℝ) × (κ → ℝ) => |g z.1| * 1) τ :=
        hi.abs.mul_prod (integrable_const (1:ℝ))
      refine hh.mono' ?_ (.of_forall fun z => ?_)
      · have h₁ : Measurable fun z : (κ → ℝ) × (κ → ℝ) => ((g z.1 * unit κ : ℝ) : ℂ) := by fun_prop
        have h₂ : Measurable fun z : (κ → ℝ) × (κ → ℝ) =>
            Complex.exp (Complex.I * (∑ i, z.2 i * (z.1 i - S i w) : ℝ)) := by fun_prop
        exact (h₁.mul h₂).aestronglyMeasurable
      · change ‖_ * _‖ ≤ _
        rw [norm_mul,Complex.norm_exp_I_mul_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_mul,
          abs_of_nonneg (unit_bound (κ := κ)).1,mul_one,mul_one]
        exact mul_le_of_le_one_right (abs_nonneg _) (unit_bound (κ := κ)).2
    rw [show (∫ z, F w z ∂τ) = conj (u w) * ∫ z, P z ∂τ from integral_const_mul _ _,integral_prod _ hP]
    have ha := average_wave g fun i => S i w
    rw [show (∫ ξ, g (fun i => S i w + ξ i) ∂normal κ) = ∫ ξ, g ((fun i => S i w) + ξ) ∂normal κ from rfl,ha]
    congr 1
    refine integral_congr_ae (.of_forall fun y => ?_)
    change (∫ θ, ((g y * unit κ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (∑ i, θ i * (y i - S i w) : ℝ)) ∂normal κ) = _
    exact integral_const_mul _ _
  have hwave (z : (κ → ℝ) × (κ → ℝ)) : |(∫ w, F w z ∂μ).re| ≤ |g z.1| * m := by
    let f (w : X) : ℂ := Complex.exp (Complex.I * ((∑ i, z.2 i * z.1 i) + ∑ i, -z.2 i * S i w : ℝ))
    have hf : MemLp f 2 μ := by
      refine MemLp.of_bound ?_ 1 (.of_forall fun w => (Complex.norm_exp_I_mul_ofReal _).le)
      exact (show Measurable f by unfold f; fun_prop).aestronglyMeasurable
    have he : (∫ w, F w z ∂μ) = (g z.1 * unit κ : ℝ) * ⟪u,hf.toLp f⟫_ℂ := by
      rw [L2.inner_def,← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with w hw
      rw [hw,RCLike.inner_apply]
      have hh : (∑ i, z.2 i * (z.1 i - S i w) : ℝ) = (∑ i, z.2 i * z.1 i) + ∑ i, -z.2 i * S i w := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      change conj (u w) * (_ * Complex.exp (Complex.I * (∑ i, z.2 i * (z.1 i - S i w) : ℝ))) = _
      rw [hh]
      ring
    rw [he,Complex.re_ofReal_mul,← hu,abs_mul,abs_mul,abs_of_nonneg (unit_bound (κ := κ)).1]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (unit_bound (κ := κ)).2)
      (hm (fun i => -z.2 i) (∑ i, z.2 i * z.1 i) _ hf.coeFn_toLp) (abs_nonneg _) (abs_nonneg _)
  have hL : L v = ∫ z, (∫ w, F w z ∂μ).re ∂τ := by
    rw [hu,L2.inner_def]
    have h₁ : (∫ w, ⟪u w,v w⟫_ℂ ∂μ) = ∫ w, ∫ z, F w z ∂τ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hv] with w hw
      rw [hsec,hw,RCLike.inner_apply,mul_comm]
    rw [h₁,integral_integral_swap hF]
    exact (integral_re hF.integral_prod_right).symm
  rw [hL,← Real.norm_eq_abs]
  have hbd : Integrable (fun z : (κ → ℝ) × (κ → ℝ) => |g z.1| * m) τ :=
    hi.abs.mul_prod (integrable_const m)
  refine (norm_integral_le_of_norm_le hbd
    (.of_forall fun z => (Real.norm_eq_abs _).trans_le (hwave z))).trans ?_
  rw [integral_prod_mul (fun y => |g y|) (fun _ => m),integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_right hb hm₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Dense
import Mathlib.Tactic.Ring

/-! Taking mixed right derivatives requires only nonnegative linear combinations of the field coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility

open MeasureTheory Filter Real
open scoped Topology
open Current.Lattice.Unique (quotient_bound exp_sum_le)

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {n : ℕ} (Z : Ω → ℝ) (X : Fin n → Ω → ℝ)

def diff (t : ℝ) (ω : Ω) : ℝ := ∏ k, t⁻¹ * (exp (t * X k ω) - 1)

omit [IsFiniteMeasure ρ] in
theorem mix {t : ℝ}
    (h : ∀ F : Finset (Fin n), Integrable (fun ω => Z ω * exp (∑ k ∈ F, t * X k ω)) ρ ∧
      (∫ ω, Z ω * exp (∑ k ∈ F, t * X k ω) ∂ρ) = 0) :
    (∫ ω, Z ω * diff X t ω ∂ρ) = 0 := by
  classical
  let d (F : Finset (Fin n)) := t⁻¹ ^ n * ∏ _k ∈ Finset.univ \ F, (-1 : ℝ)
  have he (ω : Ω) : Z ω * diff X t ω =
      ∑ F ∈ Finset.univ.powerset, d F * (Z ω * exp (∑ k ∈ F, t * X k ω)) := by
    simp only [diff,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      sub_eq_add_neg]
    rw [Finset.prod_add,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Real.exp_sum]
    unfold d
    ring
  simp_rw [he]
  rw [integral_finsetSum _ fun F _ => (h F).1.const_mul (d F)]
  refine Finset.sum_eq_zero fun F _ => ?_
  rw [integral_const_mul,(h F).2,mul_zero]

theorem product (hz : MemLp Z 2 ρ) (hx : ∀ k, Measurable (X k))
    (he : ∀ k, MemLp (fun ω => exp |2 * n * X k ω|) 2 ρ)
    (h : ∀ t : ℝ, 0 < t → ∀ F : Finset (Fin n),
      Integrable (fun ω => Z ω * exp (∑ k ∈ F, t * X k ω)) ρ ∧
      (∫ ω, Z ω * exp (∑ k ∈ F, t * X k ω) ∂ρ) = 0) :
    (∫ ω, Z ω * ∏ k, X k ω ∂ρ) = 0 := by
  let B (ω : Ω) := |Z ω| * (1 + ∑ k, exp |2 * n * X k ω|)
  have hb : Integrable B ρ := hz.abs.integrable_mul
    ((memLp_const (1:ℝ)).add (memLp_finsetSum _ fun k _ => he k))
  have hlim : Tendsto (fun t : ℝ => ∫ ω, Z ω * diff X t ω ∂ρ) (𝓝[>] 0)
      (𝓝 (∫ ω, Z ω * ∏ k, X k ω ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hb ?_
    · refine .of_forall fun t => hz.aestronglyMeasurable.mul ?_
      exact (Finset.measurable_fun_prod _ fun k _ => measurable_const.mul
        ((Real.measurable_exp.comp (measurable_const.mul (hx k))).sub measurable_const)).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
      refine .of_forall fun ω => ?_
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [diff,Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ =>
        quotient_bound ht.1 ht.2 (X k ω)).trans ?_
      rw [← Real.exp_sum]
      exact exp_sum_le fun k => X k ω
    · refine .of_forall fun ω => Tendsto.const_mul _ (tendsto_finsetProd _ fun k _ => ?_)
      have hd : HasDerivAt (fun t : ℝ => exp (t * X k ω)) (X k ω) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (X k ω)).exp
      simpa only [zero_add,zero_mul,Real.exp_zero,smul_eq_mul] using hd.tendsto_slope_zero_right
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (mix Z X (h t ht)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility
end

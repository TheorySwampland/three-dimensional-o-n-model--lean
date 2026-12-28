module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Pairing
public import UniqueCFT.Analysis.Rigidity.Gradient.Ideal
import Mathlib.Tactic.Positivity

/-! Return from integral dependence of Taylor series to local estimates
for real functions in the original chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter Module UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc
open scoped Topology

variable {σ ι κ : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ]

omit [Fintype ι] in
private theorem dependent_of_scalar
    {u : ι → (σ → ℝ) → ℝ} {v : (σ → ℝ) → ℝ}
    (hu : ∀ i, AnalyticAt ℝ (u i) 0) (hv : AnalyticAt ℝ v 0)
    (hd : Dependent (fun i => scalar (u i)) (scalar v)) :
    Dependent (fun i => convergentScalar (hu i)) (convergentScalar hv) := by
  obtain ⟨n,hn⟩ := hd
  refine ⟨n,PreservesConstants.mem_ideal (Approx.preserves σ) _ _ ?_⟩
  rw [map_pow,Ideal.map_mul,Ideal.map_pow,Ideal.map_sup,Ideal.map_span,
    ← Set.range_comp,Ideal.map_span,Set.image_singleton]
  exact hn

theorem norm_le_of_scalar {u : ι → (σ → ℝ) → ℝ} {v : κ → (σ → ℝ) → ℝ}
    (hu : ∀ i, AnalyticAt ℝ (u i) 0) (hv : ∀ k, AnalyticAt ℝ (v k) 0)
    (hd : ∀ k, Dependent (fun i => scalar (u i)) (scalar (v k))) :
    ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 (0:σ → ℝ),
      ‖fun k => v k x‖ ≤ C * ‖fun i => u i x‖ := by
  have hb : BoundedImage (Approx.realize σ) := by
    apply bounded_of_continuous
    intro r
    obtain ⟨w,hw,hc,_⟩ := smooth_realization r
    exact ⟨w,hw,hc.continuousAt⟩
  let m (x : σ → ℝ) := ‖fun i => u i x‖
  have he (i : ι) : convergentScalar (hu i) ∈ hb.control m := by
    apply hb.generator (realize_scalar (hu i))
    refine Eventually.of_forall fun x => ?_
    rw [Complex.norm_real]
    exact norm_le_pi_norm (fun j => u j x) i
  have h (k : κ) : ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 (0:σ → ℝ), ‖v k x‖ ≤ C * m x := by
    simpa only [Complex.norm_real] using
      (dependent_of_scalar hu (hv k) (hd k)).estimate hb (realize_scalar (hv k))
        (fun _ => norm_nonneg _) he
  choose C hC hbound using h
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun k _ => (hC k).le)
  refine ⟨(∑ k, C k)+1,by positivity,?_⟩
  filter_upwards [eventually_all.mpr hbound] with x hx
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k =>
    (hx k).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ k)).trans (lt_add_one _).le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq ι] (b : Basis ι ℝ E) {f : E → E} {h : κ → (ι → ℝ) → ℝ}
    {F : ι → MvPowerSeries ι ℂ}

omit [Fintype κ] [FiniteDimensional ℝ E] in
private theorem dependent_of_replacement (hint : ∀ k, Dependent F (scalar (h k)))
    (hmod : ∀ i, F i - scalar (residual b f i) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range fun k => scalar (h k))) :
    ∀ k, Dependent (fun i => scalar (residual b f i)) (scalar (h k)) := by
  have : IsDomain (MvPowerSeries ι ℂ) := NoZeroDivisors.to_isDomain _
  intro k
  apply dependent_of_jets (residual_series ι)
  intro n φ hl hz
  exact jet_zero_of_replacement hint hmod φ hl hz _ (Ideal.subset_span (Set.mem_range_self k))

/-- The lower force bound holds also when the replacement vanishes. -/
theorem generator_bound_of_replacement
    (hf : AnalyticAt ℝ f 0) (hh : ∀ k, AnalyticAt ℝ (h k) 0)
    (hint : ∀ k, Dependent F (scalar (h k)))
    (hmod : ∀ i, F i - scalar (residual b f i) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range fun k => scalar (h k))) :
    ∃ K > (0:ℝ), ∀ᶠ x in 𝓝 (0:E), ‖fun k => h k (b.equivFunL x)‖ ≤ K * ‖f x‖ := by
  obtain ⟨C,hC,hbound⟩ := norm_le_of_scalar (analytic_residual b hf) hh
    (dependent_of_replacement b hint hmod)
  let A := b.equivFunL.toContinuousLinearMap
  have ht : Tendsto b.equivFunL (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using b.equivFunL.continuous.tendsto 0
  refine ⟨C * (‖A‖ + 1),by positivity,?_⟩
  filter_upwards [ht.eventually hbound] with x hx
  simp only [Arc.residual,ContinuousLinearEquiv.symm_apply_apply] at hx
  rw [mul_assoc]
  exact hx.trans (mul_le_mul_of_nonneg_left (A.le_of_opNorm_le (lt_add_one _).le _) hC.le)

theorem force_bound_of_factorization
    (hf : AnalyticAt ℝ f 0) (hh : ∀ k, AnalyticAt ℝ (h k) 0)
    {V : ι → κ → MvPowerSeries ι ℂ}
    (hV : ∀ i, scalar (residual b f i) = ∑ k, V i k * scalar (h k)) :
    ∃ K > (0:ℝ), ∀ᶠ x in 𝓝 (0:E), ‖f x‖ ≤ K * ‖fun k => h k (b.equivFunL x)‖ := by
  have hd (i : ι) : Dependent (fun k => scalar (h k)) (scalar (residual b f i)) := by
    refine ⟨0,?_⟩
    rw [pow_one,pow_zero,mul_one,hV]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_range_self k))
  obtain ⟨C,hC,hbound⟩ := norm_le_of_scalar hh (analytic_residual b hf) hd
  let A := b.equivFunL.symm.toContinuousLinearMap
  have ht : Tendsto b.equivFunL (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using b.equivFunL.continuous.tendsto 0
  refine ⟨(‖A‖ + 1) * C,by positivity,?_⟩
  filter_upwards [ht.eventually hbound] with x hx
  simp only [Arc.residual,ContinuousLinearEquiv.symm_apply_apply] at hx
  have hl := A.le_of_opNorm_le (lt_add_one _).le (b.equivFunL (f x))
  rw [show A (b.equivFunL (f x)) = f x from b.equivFunL.symm_apply_apply _] at hl
  rw [mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_left hx (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end

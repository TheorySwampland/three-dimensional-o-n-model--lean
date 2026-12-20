module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Sampling
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Riemann
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The normalized energy on forward lattice bonds. The mean value theorem
evaluates each slope at a point within two mesh widths of any position in
the corresponding cell. This gives a common compact bound and convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open Critical (Spacing RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite latticePoint norm_latticePoint_translationSite_sub_le)
open scoped Topology

/-- Forward difference per unit physical length in coordinate direction `i`. -/
def gridSlope (R : Scale) (f : RealTest) (i : Fin 3) (x : Site) : ℝ :=
  R.val * (f (samplePoint R (x + Pi.single i 1)) - f (samplePoint R x))

/-- Real form of the cell integral for data indexed by lattice sites. -/
theorem integral_grid_real (b : Spacing) (u : Site → ℝ)
    (hi : Integrable fun x => u (translationSite b.val x)) :
    (∫ x, u (translationSite b.val x)) = ∑' z : Site, b.val^3 * u z := by
  have h (z : Site) : translationSite b.val (latticePoint b.val z) = z := by
    funext i
    simp [translationSite,latticePoint,mul_div_cancel_left₀ _ b.property.ne']
  have he := Critical.integral_grid (F := fun y => (u (translationSite b.val y) : ℂ)) b
    (by simpa only [h] using! hi.ofReal (𝕜 := ℂ))
  apply Complex.ofReal_injective
  simpa only [h,integral_complex_ofReal,Complex.ofReal_tsum,Complex.ofReal_mul,
    Complex.real_smul] using he

theorem samplePoint_step (R : Scale) (i : Fin 3) (x : Site) :
    samplePoint R (x + Pi.single i 1) - samplePoint R x =
      R.val⁻¹ • (Pi.single i 1 : Point 2) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [samplePoint,add_div,one_div]
  · simp [samplePoint,Pi.single_eq_of_ne h]

theorem gridSlope_eq_fderiv (R : Scale) (f : RealTest) (i : Fin 3) (x : Site) :
    ∃ z : Point 2, ‖z - samplePoint R x‖ ≤ R.val⁻¹ ∧
      gridSlope R f i x = fderiv ℝ f z (Pi.single i 1) := by
  have hp := inv_pos.mpr R.property
  have hx := Metric.mem_closedBall_self (x := samplePoint R x) hp.le
  have hy : samplePoint R (x + Pi.single i 1) ∈ Metric.closedBall (samplePoint R x) R.val⁻¹ := by
    rw [Metric.mem_closedBall,dist_eq_norm,samplePoint_step,norm_smul,Pi.norm_single,
      norm_one,mul_one,Real.norm_of_nonneg hp.le]
  obtain ⟨z,hz,he⟩ := domain_mvt (f := ⇑f) (f' := fderiv ℝ f)
    (fun y _ => (f.hasFDerivAt y).hasFDerivWithinAt) (convex_closedBall _ _) hx hy
  refine ⟨z,?_,?_⟩
  · rw [← dist_eq_norm,← Metric.mem_closedBall]
    exact (convex_closedBall _ _).segment_subset hx hy hz
  · rw [gridSlope,he,samplePoint_step,map_smul,smul_eq_mul,mul_inv_cancel_left₀ R.property.ne']

/-- The cell anchor and the intermediate point each move at most one mesh width. -/
theorem gridSlope_cell_eq_fderiv (R : Scale) (f : RealTest) (i : Fin 3) (y : Point 2) :
    ∃ z : Point 2, ‖z - y‖ ≤ R.val⁻¹ + R.val⁻¹ ∧
      gridSlope R f i (translationSite R.val⁻¹ y) = fderiv ℝ f z (Pi.single i 1) := by
  let x := translationSite R.val⁻¹ y
  have hs : ‖samplePoint R x - y‖ ≤ R.val⁻¹ := by
    have h : samplePoint R x = latticePoint R.val⁻¹ x := by
      funext j
      simp [samplePoint,latticePoint,div_eq_mul_inv,mul_comm]
    rw [h]
    exact norm_latticePoint_translationSite_sub_le (inv_pos.mpr R.property) y
  obtain ⟨z,hz,he⟩ := gridSlope_eq_fderiv R f i x
  refine ⟨z,?_,he⟩
  rw [← sub_add_sub_cancel z (samplePoint R x) y]
  exact (norm_add_le _ _).trans (add_le_add hz hs)

theorem tendsto_gridSlope_sq {R : ℕ → Scale} (hR : Tendsto R atTop atTop) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) (i : Fin 3) :
    Tendsto (fun n => ∑' x : Site, ((R n).val⁻¹)^3 * gridSlope (R n) f i x ^ 2)
      atTop (𝓝 (∫ y, (fderiv ℝ f y (Pi.single i 1))^2)) := by
  let a (n : ℕ) : Spacing := ⟨(R n).val⁻¹,inv_pos.mpr (R n).property⟩
  let g (y : Point 2) := fderiv ℝ f y (Pi.single i 1)
  have hc : Continuous g :=
    ((f.smooth 1).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg : HasCompactSupport g := hf.fderiv_apply ℝ (Pi.single i 1)
  obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support hg
  obtain ⟨M,_,hM⟩ := hg.exists_pos_le_norm
  let bound := (Metric.closedBall (0 : Point 2) (M + 2)).indicator (fun _ => C ^ 2)
  have hi : Integrable bound :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  let u (n : ℕ) (x : Site) := gridSlope (R n) f i x ^ 2
  let v (n : ℕ) (y : Point 2) := u n (translationSite (a n).val y)
  have hm (n) : AEStronglyMeasurable (v n) volume :=
    ((measurable_of_countable (u n)).comp (Critical.measurable_translationSite (a n))).aestronglyMeasurable
  have ha : Tendsto (fun n => (a n).val) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_Ioi_atTop.mp hR)
  have hb : ∀ᶠ n in atTop, ∀ y, ‖v n y‖ ≤ bound y := by
    filter_upwards [ha.eventually_le_const zero_lt_one] with n hn y
    obtain ⟨z,hz,he⟩ := gridSlope_cell_eq_fderiv (R n) f i y
    change (R n).val⁻¹ ≤ 1 at hn
    change ‖gridSlope (R n) f i (translationSite (R n).val⁻¹ y) ^ 2‖ ≤ _
    rw [he]
    change ‖g z ^ 2‖ ≤ _
    by_cases hy : y ∈ Metric.closedBall (0 : Point 2) (M + 2)
    · rw [show bound y = C ^ 2 from Set.indicator_of_mem hy _,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC z) _
    · rw [show bound y = 0 from Set.indicator_of_notMem hy _]
      rw [Metric.mem_closedBall,dist_zero_right,not_le] at hy
      rw [norm_sub_rev] at hz
      have h : M ≤ ‖z‖ := by linarith [norm_le_norm_sub_add y z]
      simp [hM z h]
  have ht (y : Point 2) : Tendsto (fun n => v n y) atTop (𝓝 (g y ^ 2)) := by
    choose z hz he using fun n => gridSlope_cell_eq_fderiv (R n) f i y
    have h : Tendsto z atTop (𝓝 y) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) hz (by simpa only [zero_add] using ha.add ha)
    exact (((hc.tendsto y).comp h).pow 2).congr fun n => congrArg (· ^ 2) (he n).symm
  have hlim : Tendsto (fun n => ∫ y, v n y) atTop (𝓝 (∫ y, g y ^ 2)) :=
    tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall hm)
      (hb.mono fun _ h => Eventually.of_forall h) hi (Eventually.of_forall ht)
  apply hlim.congr'
  filter_upwards [hb] with n hn
  exact integral_grid_real (a n) (u n) (hi.mono' (hm n) (Eventually.of_forall hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end

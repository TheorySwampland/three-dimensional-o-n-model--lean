module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Definition

/-! Average on the cells of a finite record. Integrated absolute
error is contracted, including on cells of probability zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter
open Compact (Approx Joint)

variable {Ω I J : Type} [m : MeasurableSpace Ω]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {μ : Measure Ω} {u : Ω → I} {f g : Ω → ℝ}

theorem cells (hu : Measurable u) (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ i, ∫ x in cell u i, f x ∂μ := by
  have h : Pairwise (Function.onFun Disjoint (cell u)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (Eq.trans (Eq.symm hi) hj)
  have he : (⋃ i, cell u i) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨u x,rfl⟩
  simpa only [he,setIntegral_univ] using
    integral_iUnion_fintype (measurable_cell hu) h (fun _ => hf.integrableOn)

theorem integrable_select (hu : Measurable u) {G : I → Ω → ℝ}
    (hg : ∀ i, Integrable (G i) μ) : Integrable (fun x => G (u x) x) μ := by
  classical
  have he (x : Ω) : G (u x) x = ∑ i, (cell u i).indicator (G i) x := by
    rw [Finset.sum_eq_single (u x)]
    · exact (Set.indicator_of_mem (show x ∈ cell u (u x) from rfl) _).symm
    · exact fun i _ hi => Set.indicator_of_notMem (show x ∉ cell u i from Ne.symm hi) _
    · simp
  simp_rw [he]
  exact integrable_finsetSum _ fun i _ => (hg i).indicator (measurable_cell hu i)

variable [IsFiniteMeasure μ]

theorem integrable_average (μ : Measure Ω) [IsFiniteMeasure μ]
    (hu : Measurable u) (f : Ω → ℝ) : Integrable (average μ u f) μ :=
  integrable_select hu (G := fun i _ => (∫ a in cell u i, f a ∂μ) / μ.real (cell u i))
    (fun _ => integrable_const _)

theorem integral_values (hu : Measurable u) (c : I → ℝ) :
    (∫ x, c (u x) ∂μ) = ∑ i, μ.real (cell u i) * c i := by
  rw [cells hu (integrable_select hu (G := fun i _ => c i) (fun _ => integrable_const _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : Set.EqOn (fun x => c (u x)) (fun _ => c i) (cell u i) :=
    fun _ hi => congrArg c hi
  rw [setIntegral_congr_fun (measurable_cell hu i) he,setIntegral_const,smul_eq_mul]

theorem cell_cancel {D : Set Ω} :
    μ.real D * ((∫ x in D, f x ∂μ) / μ.real D) = ∫ x in D, f x ∂μ := by
  by_cases he : μ D = 0
  · simp [Measure.restrict_eq_zero.mpr he]
  exact mul_div_cancel₀ _ (ENNReal.toReal_pos he (measure_ne_top μ D)).ne'

theorem average_contract (hu : Measurable u) (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, |average μ u f x - average μ u g x| ∂μ) ≤ ∫ x, |f x - g x| ∂μ := by
  let c (i : I) := |(∫ a in cell u i, f a ∂μ) / μ.real (cell u i) -
    (∫ a in cell u i, g a ∂μ) / μ.real (cell u i)|
  change (∫ x, c (u x) ∂μ) ≤ _
  rw [cells hu (f := fun x => |f x - g x|) (hf.sub hg).abs,integral_values hu c]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold c
  conv_lhs =>
    lhs
    rw [← abs_of_nonneg (measureReal_nonneg (μ := μ) (s := cell u i))]
  rw [← abs_mul,mul_sub,cell_cancel,cell_cancel,
    ← integral_sub hf.integrableOn hg.integrableOn]
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := μ.restrict (cell u i)) (fun x => f x - g x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

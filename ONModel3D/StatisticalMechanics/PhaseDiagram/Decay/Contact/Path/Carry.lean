module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Trace
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The chains as operators on bounded functions of the table, and the unique
solution of the first-step equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge hiding Graph
open Walk (series step series_le)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)

/-- Bounded measurable functions of the admissible tables. -/
structure Good (f : (I → ℝ) → ℂ) : Prop where
  measurable : Measurable f
  bound : ∃ M, ∀ q, Inside q → ‖f q‖ ≤ M

theorem one_le_majorant {q : I → ℝ} (h : 0 ≤ q) : 1 ≤ majorant g q :=
  Real.one_le_exp (mul_nonneg (zero_le_one.trans (speed_pos g)) (Finset.sum_nonneg fun x _ => h x))

theorem trace_mass (a b : I) (q : I → ℝ) :
    trace g a b q Set.univ ≤ ENNReal.ofReal (majorant g (clip q)) := by
  rw [← lintegral_one]
  refine (lintegral_trace g a b q measurable_one).le.trans ?_
  refine series_le g (measurable_closing b measurable_one) (Q := 1)
    (F := fun _ h => ENNReal.ofReal (majorant g (h 0))) ?_ a _ (clip_inside q).1 (clip_inside q).2
  intro i h h0 h1
  have hc : Continuous fun t : ℝ => majorant g (Function.update (h 0) i t) := by
    simp only [majorant_update]
    fun_prop
  have hm : ∫⁻ t in Set.Ioo 0 (h 0 i), ENNReal.ofReal (majorant g (Function.update (h 0) i t)) ≤
      ENNReal.ofReal (majorant g (h 0) / speed g) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hc.intervalIntegrable 0 (h 0 i)).1.mono_set Set.Ioo_subset_Ioc_self)
      (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ h 0 i from h0 i)]
    exact ENNReal.ofReal_le_ofReal (integral_majorant g i (h 0))
  have hT : closing b (1 : (I → ℝ) → ℝ≥0∞) i h ≤ ENNReal.ofReal (majorant g (h 0) / speed g) := by
    refine le_trans ?_ hm
    unfold closing
    split_ifs with hb
    · subst hb
      refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
      change (1 : ℝ≥0∞) ≤ _
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_majorant g
        (fun x => (Inside.update ⟨h0, h1⟩ i ht.1.le ht.2.le).1 x))
    · exact zero_le
  have hs : step g (fun _ h => ENNReal.ofReal (majorant g (h 0))) i h ≤
      ENNReal.ofReal (∑ c, g.jump i c) * ENNReal.ofReal (majorant g (h 0) / speed g) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun c _ => g.jump_nonneg i c, Finset.sum_mul]
    exact Finset.sum_le_sum fun c _ => mul_le_mul_right hm _
  refine (add_le_add hT hs).trans ?_
  have hJ : 0 ≤ ∑ c, g.jump i c := Finset.sum_nonneg fun c _ => g.jump_nonneg i c
  have hv : 0 ≤ majorant g (h 0) / speed g :=
    div_nonneg (Real.exp_pos _).le (zero_le_one.trans (speed_pos g))
  rw [← ENNReal.ofReal_mul hJ, ← ENNReal.ofReal_add hv (mul_nonneg hJ hv)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← one_add_mul, ← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le (speed_pos g)), mul_comm]
  exact mul_le_mul_of_nonneg_left (row_le g i) (Real.exp_pos _).le

/-- The largest mass of the chains between two sites. -/
def ceiling : ℝ := Real.exp (speed g * Fintype.card I)

theorem trace_le (a b : I) (q : I → ℝ) :
    trace g a b q Set.univ ≤ ENNReal.ofReal (ceiling g) := by
  refine (trace_mass g a b q).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (speed_pos g))
  exact (Finset.sum_le_sum fun x _ => (clip_inside q).2 x).trans (by simp)

/-- The chains from `a` to `b` as a kernel on the tables. -/
def chain (a b : I) : Kernel (I → ℝ) (I → ℝ) := ⟨trace g a b, measurable_trace g a b⟩

instance (a b : I) : IsFiniteKernel (chain g a b) :=
  ⟨ENNReal.ofReal (ceiling g), ENNReal.ofReal_lt_top, trace_le g a b⟩

instance (a b : I) (q : I → ℝ) : IsFiniteMeasure (trace g a b q) :=
  ⟨(trace_le g a b q).trans_lt ENNReal.ofReal_lt_top⟩

theorem trace_inside (a b : I) (q : I → ℝ) : ∀ᵐ r ∂trace g a b q, Inside r ∧ r ≤ clip q := by
  have hs : MeasurableSet {r : I → ℝ | Inside r ∧ r ≤ clip q} :=
    (measurableSet_Ici.inter measurableSet_Iic).inter measurableSet_Iic
  refine (ae_map_iff (f := fun h : History I => h 0) (measurable_pi_apply 0).aemeasurable hs).mpr ?_
  filter_upwards [Walk.paths_bound g a b (h := initial (clip q)) (clip_inside q).1] with u hu
  exact ⟨⟨hu.1, hu.2.trans (clip_inside q).2⟩, hu.2⟩

theorem Good.integrable {f : (I → ℝ) → ℂ} (hf : Good f) (a b : I) (q : I → ℝ) :
    Integrable f (trace g a b q) := by
  obtain ⟨M, hM⟩ := hf.bound
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable M
    ((trace_inside g a b q).mono fun r hr => hM r hr.1)

/-- The operator of the chains from `a` to `b`. -/
def carry (a b : I) (f : (I → ℝ) → ℂ) (q : I → ℝ) : ℂ := ∫ r, f r ∂trace g a b q

theorem Good.carry {f : (I → ℝ) → ℂ} (hf : Good f) (a b : I) : Good (carry g a b f) := by
  obtain ⟨M, hM⟩ := hf.bound
  refine ⟨(hf.measurable.stronglyMeasurable.integral_kernel (κ := chain g a b)).measurable,
    M * ceiling g, fun q _ => ?_⟩
  refine (norm_integral_le_of_norm_le_const ((trace_inside g a b q).mono fun r hr => hM r hr.1)).trans ?_
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine mul_le_mul_of_nonneg_left ?_ h0
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (trace_le g a b q)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end

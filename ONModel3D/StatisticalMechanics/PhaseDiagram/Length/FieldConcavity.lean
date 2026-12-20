module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.FieldWard
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Cumulant
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.AxisWeight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Expansion

/-! Finite-volume curvature with three marked potentials, or any
collection of continuous site potentials concave on the spin interval.
The two free axes and two observed axes suffice in dimension four.
See continuity/sphere.md, lines 27–32. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Length

open QuantumFieldTheory.SpinField.Critical.Charge
open QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
open Set ProbabilityTheory

theorem logTilt_add {S : Type*} [MeasurableSpace S] [TopologicalSpace S]
    [OpensMeasurableSpace S] [CompactSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    {V X : S → ℝ} (hV : Continuous V) (hX : Continuous X) (x : ℝ) :
    logTilt μ (fun z => V z + x * X z) = logTilt μ V + cgf X (μ.tilted V) x := by
  have hv : Integrable (fun z => Real.exp (V z)) μ :=
    hV.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hx : Integrable (fun z => Real.exp (V z + x * X z)) μ :=
    (hV.add (hX.const_mul x)).rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : mgf X (μ.tilted V) x =
      (∫ z, Real.exp (V z + x * X z) ∂μ) / ∫ z, Real.exp (V z) ∂μ := by
    rw [mgf,integral_tilted,← integral_div]
    exact integral_congr_ae (ae_of_all _ fun _ => by
      simp only [smul_eq_mul,div_mul_eq_mul_div,Real.exp_add])
  unfold logTilt
  rw [cgf,he,Real.log_div (integral_exp_pos hx).ne' (integral_exp_pos hv).ne',add_sub_cancel]

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]
    {β : ℝ} {i j : Fin N} {u v : Residual i j}

theorem concaveOn_axis_cgf (hij : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (huv : u ≠ v) (V : T → ℝ → ℝ) (hv : ∀ a, Continuous (V a))
    (hc : ∀ a, ConcaveOn ℝ (Icc (-1) 1) (V a)) (h : T → ℝ) (hh : ∀ a, 0 ≤ h a) :
    ConcaveOn ℝ (Ioi 0) (fun t => cgf (axisSum v.val h)
      (backgroundLaw β π (admissible_axisWeight u V hv hc)).toMeasure (Real.sqrt t)) := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_axisSum v.val h).continuousOn
  refine concaveOn_cgf_sqrt _ (continuous_axisSum v.val h).measurable
    (B := B) (fun η => by rw [← Real.norm_eq_abs]; exact hB η (mem_univ _)) ?_
  intro x hx
  have he : (fun η => x * axisSum v.val h η) = axisSum v.val (fun a => x * h a) := by
    funext η
    simp only [axisSum,Finset.mul_sum,mul_assoc]
  rw [he]
  exact variance_field_le_mean hij hβ π huv (admissible_axisWeight u V hv hc)
    (fun a y z he => by simp only [axisWeight,he]) _ (fun a => mul_nonneg hx.le (hh a))

theorem concaveOn_logTilt (hij : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (huv : u ≠ v) (V : T → ℝ → ℝ) (hv : ∀ a, Continuous (V a))
    (hc : ∀ a, ConcaveOn ℝ (Icc (-1) 1) (V a)) (h : T → ℝ) (hh : ∀ a, 0 ≤ h a) :
    ConcaveOn ℝ (Ioi 0) (fun t =>
      logTilt (torusLaw N β π).toMeasure (fun η =>
        (∑ a, V a ((η a).val u.val)) + Real.sqrt t * axisSum v.val h η)) := by
  let W (η : T → Spin N) := ∑ a, V a ((η a).val u.val)
  have hw : Continuous W := continuous_finsetSum _ fun a _ =>
    (hv a).comp ((EuclideanSpace.proj u.val).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply a)))
  have he := concaveOn_axis_cgf hij hβ π huv V hv hc h hh
  rw [backgroundLaw_axisWeight β π u V hv hc] at he
  convert (concaveOn_const (logTilt (torusLaw N β π).toMeasure W) (convex_Ioi _)).add he using 1
  funext t
  exact logTilt_add _ hw (continuous_axisSum v.val h) _

end Length

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end

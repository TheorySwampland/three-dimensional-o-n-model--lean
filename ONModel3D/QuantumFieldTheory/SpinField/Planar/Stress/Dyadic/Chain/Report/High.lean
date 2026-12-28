module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Wave
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Gaussian

/-!
# Gaussian frequencies outside a coordinate box

Two exponential tilts per coordinate dominate the indicator of the
complement. The bound is measured directly in the standard Gaussian law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

open StatisticalMechanics.FixedCenter.Large.Window (noise)
open ProbabilityTheory
variable {I : Type} [Fintype I]

def tilt (r : ℝ) (i : I) (ξ : I → ℝ) : ℝ :=
  Real.exp (-(r ^ 2)) * Real.exp (r * ξ i)

def outside (R : ℝ) (ξ : I → ℝ) : ℝ := ∑ i, (tilt R i ξ + tilt (-R) i ξ)

theorem tilt_integrable (r : ℝ) (i : I) : Integrable (tilt r i) (noise I) :=
  ((measurePreserving_eval (fun _ : I => gaussianReal 0 1) i).integrable_comp_of_integrable
    (integrable_exp_mul_gaussianReal r)).const_mul _

theorem tilt_value (r : ℝ) (i : I) : (∫ ξ, tilt r i ξ ∂noise I) = Real.exp (-(r ^ 2) / 2) := by
  have hp := measurePreserving_eval (fun _ : I => gaussianReal 0 1) i
  have he : (∫ ξ, Real.exp (r * ξ i) ∂noise I) = Real.exp (r ^ 2 / 2) := by
    have ht := integral_map (μ := Measure.pi fun _ : I => gaussianReal 0 1)
      hp.measurable.aemeasurable
      ((show Measurable fun x : ℝ => Real.exp (r * x) by fun_prop).aestronglyMeasurable)
    rw [hp.map_eq] at ht
    refine ht.symm.trans ?_
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) r
  unfold tilt
  rw [integral_const_mul, he, ← Real.exp_add]
  congr 1
  ring

theorem outside_integrable (R : ℝ) : Integrable (outside R) (noise I) :=
  integrable_finsetSum _ fun i _ => (tilt_integrable R i).add (tilt_integrable (-R) i)

theorem outside_value (R : ℝ) :
    (∫ ξ, outside R ξ ∂noise I) = 2 * Fintype.card I * Real.exp (-(R ^ 2) / 2) := by
  unfold outside
  rw [integral_finsetSum (f := fun i : I => fun ξ => tilt R i ξ + tilt (-R) i ξ)
    Finset.univ (fun i _ => (tilt_integrable R i).add (tilt_integrable (-R) i))]
  simp only [integral_add (tilt_integrable _ _) (tilt_integrable _ _), tilt_value, neg_sq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [Fintype I] in
theorem tilt_pos (r : ℝ) (i : I) (ξ : I → ℝ) : 0 < tilt r i ξ := by
  unfold tilt
  positivity

theorem outside_nonneg (R : ℝ) (ξ : I → ℝ) : 0 ≤ outside R ξ :=
  Finset.sum_nonneg fun i _ => add_nonneg (tilt_pos _ i ξ).le (tilt_pos _ i ξ).le

theorem outside_one {R : ℝ} (hR : 0 ≤ R) {ξ : I → ℝ} {i : I} (h : R < |ξ i|) :
    1 ≤ outside R ξ := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => tilt R j ξ + tilt (-R) j ξ)
    (fun _ _ => add_nonneg (tilt_pos _ _ _).le (tilt_pos _ _ _).le) (Finset.mem_univ i))
  rcases lt_abs.mp h with hp | hn
  · apply le_add_of_le_of_nonneg _ (tilt_pos _ _ _).le
    rw [tilt, ← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by nlinarith)
  · apply le_add_of_nonneg_of_le (tilt_pos _ _ _).le
    rw [tilt, ← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by nlinarith)

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end

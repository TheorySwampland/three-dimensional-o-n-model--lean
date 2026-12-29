module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Compare

/-! # A pointwise bound on the angular sensitivity of a future signal -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config hit)
open NonGaussian (betaChi)
open Light.Plane

variable {ν : ProbabilityMeasure Config}

open CenterPlane
open Stiffness.Markov (level)
open Equator.Plane.Bridge (measurable_hit)
open Equator.Plane.Weight (infinite)

variable (hν : IsFreeBoundaryState betaChi ν) {i : Bit}

include hν in
theorem trim_compare (p : Index) (hi : i ∈ Patch.total p) (q : Row (Patch.total p))
    (D : Set Config) (hD : MeasurableSet[observed 2 (level 0 2)] D) :
    (ν.toMeasure.restrict (hit (trimRow ν p q))).real D ≤
      cost i * (ν.toMeasure.restrict (hit (trimRow ν p (flip hi q)))).real D := by
  unfold trimRow
  by_cases hj : i ∈ selected ν p
  · rw [trim_flip (selected_subset ν p) hi q hj]
    exact layer_compare (infinite hν _) hj _ D hD
  rw [trim_fixed (selected_subset ν p) hi q hj]
  exact le_mul_of_one_le_left measureReal_nonneg (cost_ge i)

include hν in
theorem integral_flip (p : Index) (hi : i ∈ Patch.total p) (q : Row (Patch.total p))
    {g : Config → ℂ} (hg : StronglyMeasurable[observed 2 (level 0 2)] g)
    (hgi : Integrable g ν.toMeasure) :
    ‖(∫ σ in hit (trimRow ν p (flip hi q)), g σ ∂ν.toMeasure) -
      ∫ σ in hit (trimRow ν p q), g σ ∂ν.toMeasure‖ ≤
        2*(cost i-1)*(∫ σ in hit (trimRow ν p q), ‖g σ‖ ∂ν.toMeasure) := by
  refine integral_compare_trim (observed_le 2 _) _ _ (cost_ge i)
    (trim_compare hν p hi q) ?_ hg hgi.integrableOn hgi.integrableOn
  simpa only [flip_flip] using trim_compare hν p hi (flip hi q)

def amplitude (f : Lp ℂ 2 ν.toMeasure) : Lp ℂ 2 ν.toMeasure :=
  ((Lp.memLp f).norm.ofReal (K := ℂ)).toLp (fun σ => (‖f σ‖:ℂ))

theorem amplitude_ae (f : Lp ℂ 2 ν.toMeasure) :
    ⇑(amplitude f) =ᵐ[ν.toMeasure] fun σ => (‖f σ‖:ℂ) :=
  ((Lp.memLp f).norm.ofReal (K := ℂ)).coeFn_toLp

theorem amplitude_bound (f : Lp ℂ 2 ν.toMeasure) : ‖amplitude f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [amplitude_ae f] with σ hσ
  simp [hσ]

theorem amplitude_coord (p : Index) (f : Lp ℂ 2 ν.toMeasure) (q : Row (Patch.total p)) :
    ‖readPlane ν p (amplitude f) q‖ =
      report ν p q * (∫ σ in hit (trimRow ν p q), ‖f σ‖ ∂ν.toMeasure) := by
  rw [readPlane_coord,integral_congr_ae (ae_restrict_of_ae (amplitude_ae f)),
    integral_complex_ofReal,norm_mul,Complex.norm_real,Real.norm_of_nonneg (report_nonneg ν p q),
    Complex.norm_real,Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]

include hν in
theorem coord_compare (p : Index) (hi : i ∈ Patch.total p) (q : Row (Patch.total p))
    {f : Lp ℂ 2 ν.toMeasure} (hf : f ∈ lpMeas ℂ ℂ (observed 2 (level 0 2)) 2 ν.toMeasure) :
    ‖readPlane ν p f (flip hi q) - readPlane ν p f q‖ ≤ (cost i ^ 3-1) *
      (‖readPlane ν p (amplitude f) (flip hi q)‖ + 2*‖readPlane ν p (amplitude f) q‖) := by
  have hc := report_compare hν p hi (flip hi q)
  rw [flip_flip] at hc
  rw [readPlane_coord,readPlane_coord,amplitude_coord,amplitude_coord]
  refine ratio_error (report_nonneg _ _ _) (report_nonneg _ _ _) (cost_ge i) hc
    (report_compare hν p hi q) (norm_integral_le_integral_norm _)
    (integral_nonneg (fun _ => norm_nonneg _)) ?_
  obtain ⟨g,hg,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hf
  have hgi : Integrable g ν.toMeasure := ((Lp.memLp f).ae_eq he).integrable one_le_two
  have heNorm : (fun σ => ‖f σ‖) =ᵐ[ν.toMeasure] fun σ => ‖g σ‖ :=
    Filter.EventuallyEq.fun_comp he norm
  rw [integral_congr_ae (ae_restrict_of_ae he),integral_congr_ae (ae_restrict_of_ae he),
    integral_congr_ae (ae_restrict_of_ae heNorm)]
  exact integral_flip hν p hi q hg hgi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end

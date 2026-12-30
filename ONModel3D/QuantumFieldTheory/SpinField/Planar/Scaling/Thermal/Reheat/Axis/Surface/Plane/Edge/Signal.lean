module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Smooth
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Smooth
import Mathlib.Tactic.Ring

/-! A transfer through two levels smooths the signal in every digit.
All estimates use the single flip budget at the band endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open CenterPlane
open Light.Edge (cost cost_ge flip trim_flip trim_fixed layer_compare
  integral_compare_trim amplitude amplitude_ae amplitude_bound ratio_error
  swap toll average average_apply swap_apply)

variable (β : Band)
local notation "ρ" => (XY.freeState β)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

variable {i : Bit}

theorem trim_compare (p : Index) (hi : i ∈ Patch.total p) (q : Row (Patch.total p))
    (D : Set Config) (hD : MeasurableSet[observed 2 (Stiffness.Markov.level 0 2)] D) :
    ((μ).restrict (hit (trimRow β p q))).real D ≤
      cost i * ((μ).restrict (hit (trimRow β p (flip hi q)))).real D := by
  unfold trimRow
  by_cases hj : i ∈ selected β p
  · rw [trim_flip (selected_subset β p) hi q hj]
    exact layer_compare (infinite_compare β _) hj _ D hD
  rw [trim_fixed (selected_subset β p) hi q hj]
  exact le_mul_of_one_le_left measureReal_nonneg (cost_ge i)

theorem integral_flip (p : Index) (hi : i ∈ Patch.total p) (q : Row (Patch.total p))
    {g : Config → ℂ} (hg : StronglyMeasurable[observed 2 (Stiffness.Markov.level 0 2)] g)
    (hgi : Integrable g μ) :
    ‖(∫ σ in hit (trimRow β p (flip hi q)), g σ ∂μ) -
      ∫ σ in hit (trimRow β p q), g σ ∂μ‖ ≤
        2*(cost i-1)*(∫ σ in hit (trimRow β p q), ‖g σ‖ ∂μ) := by
  refine integral_compare_trim (observed_le 2 _) _ _ (cost_ge i)
    (trim_compare β p hi q) ?_ hg hgi.integrableOn hgi.integrableOn
  simpa only [Light.Edge.flip_flip] using trim_compare β p hi (flip hi q)

theorem amplitude_coord (p : Index) (f : Lp ℂ 2 μ) (q : Row (Patch.total p)) :
    ‖readPlane β p (amplitude f) q‖ =
      report β p q * (∫ σ in hit (trimRow β p q), ‖f σ‖ ∂μ) := by
  rw [readPlane_coord,integral_congr_ae (ae_restrict_of_ae (amplitude_ae f)),
    integral_complex_ofReal,norm_mul,Complex.norm_real,Real.norm_of_nonneg (report_nonneg β p q),
    Complex.norm_real,Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]

theorem coord_compare (p : Index) (hi : i ∈ Patch.total p) (q : Row (Patch.total p))
    {f : Lp ℂ 2 μ} (hf : f ∈ lpMeas ℂ ℂ (observed 2 (Stiffness.Markov.level 0 2)) 2 μ) :
    ‖readPlane β p f (flip hi q) - readPlane β p f q‖ ≤ (cost i ^ 3-1) *
      (‖readPlane β p (amplitude f) (flip hi q)‖ + 2*‖readPlane β p (amplitude f) q‖) := by
  have hc := report_compare β p hi (flip hi q)
  rw [Light.Edge.flip_flip] at hc
  rw [readPlane_coord,readPlane_coord,amplitude_coord,amplitude_coord]
  refine ratio_error (report_nonneg _ _ _) (report_nonneg _ _ _) (cost_ge i) hc
    (report_compare β p hi q) (norm_integral_le_integral_norm _)
    (integral_nonneg (fun _ => norm_nonneg _)) ?_
  obtain ⟨g,hg,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hf
  have hgi : Integrable g μ := ((Lp.memLp f).ae_eq he).integrable one_le_two
  have heNorm : (fun σ => ‖f σ‖) =ᵐ[μ] fun σ => ‖g σ‖ :=
    Filter.EventuallyEq.fun_comp he norm
  rw [integral_congr_ae (ae_restrict_of_ae he),integral_congr_ae (ae_restrict_of_ae he),
    integral_congr_ae (ae_restrict_of_ae heNorm)]
  exact integral_flip β p hi q hg hgi
theorem translated_mem (x : Whole β) :
    timeTranslate β 2 x.val ∈
      lpMeas ℂ ℂ (observed 2 (Stiffness.Markov.level 0 2)) 2 μ := by
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
  have hp := shift_preserves β (Pi.single 0 2)
  have hm : Measurable[observed 2 (Stiffness.Markov.level 0 2)]
      (g ∘ shift (Pi.single 0 2)) := by
    apply measurable_observed ((hg.measurable.mono Recovery.Plane.face_le le_rfl).comp hp.measurable)
    intro σ τ h
    apply dependsOn_of_observed hg.measurable
    intro j hj
    apply h
    change j 0 = 0 at hj
    change ((Pi.single 0 2 : Site) + j) 0 = 2
    simp [hj]
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm.stronglyMeasurable,
    (timeTranslate_ae β 2 x.val).trans (hp.quasiMeasurePreserving.ae_eq_comp hx)⟩

theorem read_step (p : Index) (x : Whole β) :
    restrict β p (step β x) = readPlane β p (timeTranslate β 2 x.val) := by
  have h := Surface.Plane.level β x 1
  norm_num at h
  rw [h]
  rfl

theorem swap_read (p : Index) (hi : i ∈ Patch.total p)
    {f : Lp ℂ 2 μ} (hf : f ∈ lpMeas ℂ ℂ
      (observed 2 (Stiffness.Markov.level 0 2)) 2 μ) :
    ‖swap hi (readPlane β p f) - readPlane β p f‖ ≤ toll i * ‖f‖ := by
  exact Light.Edge.swap_of_coord hi (readPlane β p f) (readPlane β p (amplitude f))
    ((readPlane_bound β p (amplitude f)).trans (amplitude_bound f))
    (fun q => coord_compare β p hi q hf)

theorem swap_step (p : Index) (hi : i ∈ Patch.total p) (x : Whole β) :
    ‖swap hi (restrict β p (step β x)) - restrict β p (step β x)‖ ≤ toll i * ‖x‖ := by
  rw [read_step]
  have h := swap_read β p hi (translated_mem β x)
  rw [(timeTranslate β 2).norm_map] at h
  exact h

theorem average_step (p : Index) (hi : i ∈ Patch.total p) (x : Whole β) :
    ‖average hi (restrict β p (step β x)) - restrict β p (step β x)‖ ≤ toll i * ‖x‖ := by
  have he (v : Wave.Layer p) :
      average hi v - v = (1/2:ℂ) • (swap hi v - v) := by
    ext q
    simp only [PiLp.sub_apply,average_apply,PiLp.smul_apply,swap_apply,smul_eq_mul]
    ring
  rw [he,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(1/2:ℂ)‖ ≤ 1)).trans
    (swap_step β p hi x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge
end

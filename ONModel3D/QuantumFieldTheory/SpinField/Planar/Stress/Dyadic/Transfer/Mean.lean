module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Definition
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Averaging the rooted reading preserves its support and contracts its second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open Filter MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ}

theorem mean_measurable [SFinite μ]
    (hF : Measurable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2)) :
    Measurable (mean μ F) :=
  (hF.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable

theorem mean_dependsOn (hs : ∀ ω, DependsOn (F ω) (box r : Set Site)) :
    DependsOn (mean μ F) (box r : Set Site) := by
  intro σ τ he
  exact integral_congr_ae (.of_forall fun ω => hs ω he)

variable [IsProbabilityMeasure μ]

theorem mean_memLp
    (hF : Measurable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2))
    (hL : MemLp (fun p : Ω × SpinConfiguration 2 => F p.1 p.2) 2 (μ.prod ν.toMeasure)) :
    MemLp (mean μ F) 2 ν.toMeasure := by
  have hi := hL.integrable_sq
  refine (memLp_two_iff_integrable_sq (mean_measurable hF).aestronglyMeasurable).mpr ?_
  refine hi.integral_prod_right.mono' (((mean_measurable hF).pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [hi.prod_left_ae] with σ hσ
  have hm : Measurable (fun ω => F ω σ) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have ht := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hσ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact StatisticalMechanics.Stiffness.Stem.sq_integral_le ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end

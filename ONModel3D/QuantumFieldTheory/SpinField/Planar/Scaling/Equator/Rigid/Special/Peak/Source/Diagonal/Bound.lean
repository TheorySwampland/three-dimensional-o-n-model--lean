module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Test
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrability of both parts of a translated diagonal. The only
moving bound is the inverse power centered at the current pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : Kernel} {m : Point 2 → ℝ} {F : PairField} {d T ε C n ρ : ℝ}
    {a : X → Point 2} {u : X → ℝ}

namespace Representation

variable (h : Representation F d T ε C K m) (H : WindowBound n)

include h

theorem part_bound (hu : Measurable u) (ha : Measurable a) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (he : ∀ᵐ x ∂μ, u x ∈ Icc (0 : ℝ) 1) (ht : ∀ᵐ x ∂μ, ‖a x‖ ≤ H.δ) :
    ∀ᵐ v ∂(μ.prod (volume : Measure (Point 2))).prod volume,
      |partAt K ε n ρ u a v| ≤ H.majorCost (fee C ε) (poleAt u a) Prod.snd v := by
  have hg : ∀ᵐ p ∂μ.prod (volume : Measure (Point 2)),
      u p.1 ∈ Icc (0 : ℝ) 1 ∧ ‖a p.1‖ ≤ H.δ :=
    Measure.quasiMeasurePreserving_fst.ae (he.and ht)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg, h.price_ae μ,
    chord_range_ae (pole_measurable hu ha)] with v hv hk hp
  have hq := H.speed_oscillation hv.2 hv.1 hρ hp.2 hk.2.2.symm
  have hd := mul_nonneg (mul_nonneg (mul_nonneg (density_pos 3 v.2).le h.cost)
    (density_pos 3 v.1.2).le) (zero_le_one.trans (Insertion.loss_one h.positive))
  refine ((h.residual_bound hk.2.1 hk.2.2 hk.1 _).trans
    (mul_le_mul_of_nonneg_left hq hd)).trans_eq ?_
  simp only [WindowBound.majorCost, fee, poleAt]
  ring

omit [IsFiniteMeasure μ] in
theorem mass_bound (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (he : ∀ᵐ x ∂μ, u x ∈ Icc (0 : ℝ) 1) (ht : ∀ᵐ x ∂μ, ‖a x‖ ≤ H.δ) :
    ∀ᵐ v ∂μ.prod volume, ‖massAt m n ρ u a v‖ ≤ H.K * (density 3 v.2 * C) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (he.and ht)] with v hv
  rw [massAt, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (H.center_bound hv.2 hv.1 hρ v.2) (h.mass _) (abs_nonneg _) H.positive

theorem part_integrable (hu : Measurable u) (ha : Measurable a) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (he : ∀ᵐ x ∂μ, u x ∈ Icc (0 : ℝ) 1) (ht : ∀ᵐ x ∂μ, ‖a x‖ ≤ H.δ) :
    Integrable (partAt K ε n ρ u a) ((μ.prod volume).prod volume) := by
  refine (H.majorCost_integrable (fee_integrable μ C ε) (pole_measurable hu ha)
    measurable_snd).mono' (part_measurable h.measured hu ha _ _ _).aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs] using h.part_bound H hu ha hρ he ht

theorem mass_integrable (hu : Measurable u) (ha : Measurable a) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (he : ∀ᵐ x ∂μ, u x ∈ Icc (0 : ℝ) 1) (ht : ∀ᵐ x ∂μ, ‖a x‖ ≤ H.δ) :
    Integrable (massAt m n ρ u a) (μ.prod volume) :=
  (((density_integrable.comp_snd μ).mul_const C).const_mul H.K).mono'
    (mass_measurable h.measured_mass hu ha n ρ).aestronglyMeasurable (h.mass_bound H hρ he ht)

end Representation


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end

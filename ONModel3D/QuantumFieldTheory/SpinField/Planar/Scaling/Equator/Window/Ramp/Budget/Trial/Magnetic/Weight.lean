module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Law

/-! # Magnetic likelihoods after marginalizing hidden spins -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {U J : Finset Site} {D : Finset White.Tag} {A : Finset Tag}

theorem measurable_fill (B : Finset Site) : Measurable (fill B) :=
  ((White.measurable_fill B).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    measurable_fst.snd

theorem measurable_weight (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) : Measurable (weight ν X U D A) :=
  ((White.measurable_weight ν X U D).comp measurable_fst).mul (measurable_factor A)

theorem weight_pos (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) : 0 < weight ν X U D A p :=
  mul_pos (White.weight_pos ..) (factor_pos ..)

theorem weight_on (ν : Channel.State) (X : ℝ) (hd : ∀ j ∈ D, j.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) : On U D A (weight ν X U D A) :=
  fun p q h₁ h₂ h₃ => congrArg₂ (· * ·) (White.weight_on ν X hd p.1 q.1 h₁ h₂)
    (factor_on ha h₁ h₃)

theorem measurable_density (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) : Measurable (density ν X U J D A) :=
  (((measurable_weight ν X U D A).comp (measurable_fill (U \ J))).stronglyMeasurable.integral_prod_right'
    (ν := reference 2 (U \ J))).measurable

theorem density_on (ν : Channel.State) (X : ℝ) (J : Finset Site)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    On J D A (density ν X U J D A) := by
  intro p q h₁ h₂ h₃
  refine integral_congr_ae (ae_of_all _ fun η => weight_on ν X hd ha _ _ ?_ h₂ h₃)
  intro i hi
  by_cases h : i ∈ J
  · simp [fill,White.fill,fillRegion,h,h₁ i h]
  · simp [fill,White.fill,fillRegion,hi,h]

theorem fiber_integrable (ν : Channel.State) (X : ℝ) (U V : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) :
    Integrable (fun η => weight ν X U D A (fill V (p,η))) (reference 2 V) := by
  have h := (White.fiber_integrable ν X U V D p.1).mul_const ((3 / 2 : ℝ)^A.card)
  have hm := ((measurable_weight ν X U D A).comp (measurable_fill V)).comp
    (measurable_prodMk_left (x := p))
  refine h.mono' hm.aestronglyMeasurable (ae_of_all _ fun η => ?_)
  rw [Real.norm_of_nonneg (weight_pos ..).le]
  exact mul_le_mul_of_nonneg_left (factor_bounds A _).2 (White.weight_pos ..).le

theorem density_bounds (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) :
    White.density ν X U J D p.1 * (1 / 2 : ℝ)^A.card ≤ density ν X U J D A p ∧
    density ν X U J D A p ≤ White.density ν X U J D p.1 * (3 / 2 : ℝ)^A.card := by
  have h := White.fiber_integrable ν X U (U \ J) D p.1
  have hi := fiber_integrable ν X U (U \ J) D A p
  rw [White.density,← integral_mul_const,← integral_mul_const]
  exact ⟨integral_mono (h.mul_const _) hi fun η =>
    mul_le_mul_of_nonneg_left (factor_bounds A _).1 (White.weight_pos ..).le,
    integral_mono hi (h.mul_const _) fun η =>
    mul_le_mul_of_nonneg_left (factor_bounds A _).2 (White.weight_pos ..).le⟩

theorem density_pos (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) :
    0 < density ν X U J D A p :=
  (mul_pos (White.density_pos ..) (pow_pos (by norm_num) _)).trans_le (density_bounds ..).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end

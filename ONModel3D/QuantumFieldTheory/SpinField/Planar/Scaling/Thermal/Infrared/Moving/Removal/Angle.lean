module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Square
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge

/-! Compare arbitrary Cartesian products in a punctured thermal box
with first-component products in the full state at that temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal

open Filter
open scoped Topology InnerProductSpace

open Critical MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.ContactGrid
variable {β : ℝ} {Λ : Finset Site} {n : ℕ} {x : Fin n → Site}

open Critical.AngularCharge
open scoped ComplexConjugate

private theorem phase_le (hβ : 0 ≤ β)
    (hx : ∀ i, x i ∈ Λ) (u : Fin n → Bool) :
    ‖∫ σ, ∏ i, mode (x i) (u i) σ ∂(XY.freeLaw β Λ).toMeasure‖ ≤
      (∫ σ, ∏ i, mode (x i) (u i) σ ∂(XY.freeState β).toMeasure).re := by
  obtain ⟨p, hp⟩ := mode_character hx u
  obtain ⟨z, hz⟩ := XY.exists_align (XY.moment (XY.freeLaw β Λ) p)
  have hh := XY.readings_le_free_cluster hβ le_rfl (Finset.Subset.refl Λ)
    eventually_subset_box (XY.freeState_cluster β) p z
  rw [XY.readings_charge, XY.readings_charge_one, hz, Complex.ofReal_re] at hh
  simp only [hp]
  exact hh

theorem cartesian (hβ : 0 ≤ β)
    (hx : ∀ i, x i ∈ Λ) (l : Fin n → Fin 2) :
    |spinMoment (N := 2) (XY.freeLaw β Λ) l x| ≤
      spinMoment (XY.freeState β) (fun _ => 0) x := by
  have hu := integral_expansion (XY.freeLaw β Λ) (fun i => mode (x i))
    (fun _ => continuous_mode _) (fun i b => (2 : ℂ)⁻¹ * phase (N := 2) 1 (l i) b)
    (fun i σ => (σ (x i)).val (l i)) (fun i => mode_expand (l i) (x i))
  have hv := integral_expansion (XY.freeState β) (fun i => mode (x i)) (fun _ => continuous_mode _)
    (fun _ b => (2 : ℂ)⁻¹ * phase (N := 2) 1 0 b)
    (fun i σ => (σ (x i)).val 0) (fun i => mode_expand 0 (x i))
  change |spinMoment (XY.freeLaw β Λ) l x| ≤ _
  simp only [spinMoment]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hu,
    ← Complex.ofReal_re (∫ σ, ∏ i, (σ (x i)).val 0 ∂(XY.freeState β).toMeasure), hv, Complex.re_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  have he (b : Bool) : phase (N := 2) 1 0 b = 1 := by
    unfold phase
    exact ite_eq_right (by decide)
  have hpow : ((2 : ℂ)⁻¹)^n = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
  have hnorm (i : Fin n) :
      ‖(2 : ℂ)⁻¹ * phase (N := 2) 1 (l i) (u i)‖ = (2 : ℝ)⁻¹ := by
    erw [norm_mul, norm_phase (N := 2) 1 (l i), mul_one, norm_inv, Complex.norm_ofNat]
  rw [norm_mul, Complex.norm_prod]
  simp only [he, hnorm, mul_one, Fin.prod_const, hpow, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (phase_le hβ hx u) (by positivity)

theorem kernel (hβ : 0 ≤ β) (hx : ∀ i, x i ∈ Λ)
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2) :
    |spinKernel (XY.freeLaw β Λ) z b l x| ≤ spinKernel (XY.freeState β) z b (fun _ => 0) x := by
  simp only [spinKernel, spinWord, Finset.prod_mul_distrib, integral_const_mul, Fin.prod_const,
    abs_mul, abs_of_nonneg (pow_nonneg (z b).property.le n)]
  exact mul_le_mul_of_nonneg_left (cartesian hβ hx l) (pow_nonneg (z b).property.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Record
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Finite-dimensional distributions of the shared two-colour marks.
At criticality their masses are exactly the products used in the
punctured-box four-arm experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap
open Stress.Fixed.Gap.Arm (BondState)
open NonGaussian (betaChi)
open XY.Current (internalBonds)
open scoped ENNReal

variable {A : Finset Site} {J : LatticeBond → ℝ}

def restrict (A : Finset Site) (ω : Sample) : BondState A :=
  fun i e => ω.2 i e.val

theorem measurable_restrict (A : Finset Site) : Measurable (restrict A) :=
  Measurable.of_eval fun i => Measurable.of_eval fun e =>
    (measurable_pi_apply e.val).comp ((measurable_pi_apply i).comp measurable_snd)

private theorem coin_mass {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (v : Bool) :
    (volume {u : unitInterval | coin p u = v}).toReal = if v then p else 1 - p := by
  cases v
  · have he : {u : unitInterval | coin p u = false} = Set.Ici (⟨p, hp⟩ : unitInterval) := by
      ext u
      change (coin p u = false) ↔ p ≤ u.val
      simp [coin]
    rw [he, unitInterval.volume_Ici, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
    rfl
  · have he : {u : unitInterval | coin p u = true} = Set.Iio (⟨p, hp⟩ : unitInterval) := by
      ext u
      change (coin p u = true) ↔ u.val < p
      simp [coin]
    rw [he, unitInterval.volume_Iio, ENNReal.toReal_ofReal hp.1]
    rfl

/-- Exact conditional mass of all the specified bond bits. -/
theorem cylinder (hJ : 0 ≤ J) (σ : SpinConfiguration 2) (ω : BondState A) :
    (kernel J σ).real (restrict A ⁻¹' {ω}) =
      ∏ i, ∏ e : ↥(internalBonds A),
        if ω i e then opening J i e.val σ else 1 - opening J i e.val σ := by
  let bits (k : Fin 2 × LatticeBond) :=
    if h : k.2 ∈ internalBonds A then ω k.1 ⟨k.2, h⟩ else false
  let cell (k : Fin 2 × LatticeBond) : Set unitInterval :=
    {u | coin (opening J k.1 k.2 σ) u = bits k}
  have hm (k) : MeasurableSet (cell k) := by
    have hcoin : Measurable (coin (opening J k.1 k.2 σ)) :=
      Measurable.ite (measurableSet_lt measurable_subtypeVal measurable_const)
        measurable_const measurable_const
    exact hcoin (measurableSet_singleton _)
  let S := (Finset.univ : Finset (Fin 2)) ×ˢ internalBonds A
  have he : sample J σ ⁻¹' (restrict A ⁻¹' {ω}) = Set.pi (↑S) cell := by
    ext u
    change restrict A (sample J σ u) = ω ↔ ∀ k ∈ S, u k ∈ cell k
    constructor
    · rintro h ⟨i,e⟩ hi
      have he := (Finset.mem_product.mp hi).2
      simpa only [cell, Set.mem_ofPred_eq, bits, dite_eq_left he, restrict, sample] using
        congrFun (congrFun h i) ⟨e, he⟩
    · intro h
      funext i e
      have hk := h (i, e.val) (Finset.mem_product.mpr ⟨Finset.mem_univ _, e.property⟩)
      simpa only [cell, Set.mem_ofPred_eq, bits, dite_eq_left e.property, restrict, sample] using hk
  rw [Measure.real_def, kernel_apply J σ ((measurable_restrict A) (measurableSet_singleton _)),
    he, uniform, Measure.infinitePi_pi _ (fun i _ => hm i), ENNReal.toReal_prod]
  unfold S
  rw [Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [cell, bits, dite_eq_left e.property]
  exact coin_mass (opening_mem J hJ i e.val σ) (ω i e)

/-- The finite four-arm experiment is the restriction of the full
critical bond sample, with the identical spin configuration. -/
theorem critical (σ : SpinConfiguration 2) (ω : BondState A) :
    (kernel (fun _ => betaChi) σ).real (restrict A ⁻¹' {ω}) = Arm.kernel ω σ :=
  cylinder (fun _ => NonGaussian.Threshold.betaChi_pos.le) σ ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond
end

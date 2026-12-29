module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Root.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Partition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Project

/-! The reverse triangle inequality on each digit event controls the
distance between square roots of the two finite partitions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane (Bit word)
open Scaling.Equator.Plane.Bridge (Config Row hit measurable_hit observed_hit decompose)
open StatisticalMechanics.PhaseDiagram.Decay.Far (norm_sq_toLp)
open scoped Classical

private theorem reverse_l2 {μ : Measure Config} {u v : Config → ℂ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (√(∫ σ, ‖u σ‖^2 ∂μ) - √(∫ σ, ‖v σ‖^2 ∂μ))^2 ≤ ∫ σ, ‖u σ - v σ‖^2 ∂μ := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (hu.toLp u) (hv.toLp v)) 2
  rw [sq_abs,← MemLp.toLp_sub hu hv,norm_sq_toLp] at h
  rw [← norm_sq_toLp hu,← norm_sq_toLp hv,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact h

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

theorem rootTable_partition (u : Light.Plane.Whole ν) {A : Config → ℝ}
    (hA : ∀ D : Set Config, MeasurableSet[Recovery.Plane.face] D →
      (∫ σ in D, ‖u.val σ‖^2 ∂ν.toMeasure) = ∫ σ in D, A σ ∂ν.toMeasure)
    (f : Row s → ℝ) (hf : ∀ w, 0 ≤ f w) (hs : s ⊆ t) :
    (∑ w : Row t, (√(∫ σ in hit w, A σ ∂ν.toMeasure) -
      f (Light.Wave.restrictBits hs w) * √(ν.toMeasure.real (hit w)))^2) ≤
      ‖u - rootTable ν f‖^2 := by
  let v := rootTable ν f
  let q := u.val - v.val
  have hq := Lp.coeFn_sub u.val v.val
  calc
    _ ≤ ∑ w : Row t, ∫ σ in hit w, ‖q σ‖^2 ∂ν.toMeasure := by
      refine sum_le_sum fun w _ => ?_
      have huv : MemLp ⇑u.val 2 (ν.toMeasure.restrict (hit w)) :=
        (Lp.memLp _).mono_measure Measure.restrict_le_self
      have hvv : MemLp ⇑v.val 2 (ν.toMeasure.restrict (hit w)) :=
        (Lp.memLp _).mono_measure Measure.restrict_le_self
      let a := f (Light.Wave.restrictBits hs w)
      have hev : ⇑v.val =ᵐ[ν.toMeasure.restrict (hit w)] fun _ => (a : ℂ) := by
        filter_upwards [ae_restrict_of_ae (rootTable_ae ν f),ae_restrict_mem (measurable_hit w)]
          with σ hv hσ
        have hw : readPattern t (word σ) = w := hσ
        rw [hv]
        change (f (Light.Wave.restrictBits hs (readPattern t (word σ))) : ℂ) = (a : ℂ)
        rw [hw]
      have hil : (∫ σ in hit w, ‖v.val σ‖^2 ∂ν.toMeasure) = a^2 * ν.toMeasure.real (hit w) := by
        calc
          _ = ∫ _σ in hit w, a^2 ∂ν.toMeasure := integral_congr_ae (hev.mono fun σ he => by
            rw [he,Complex.norm_real,Real.norm_of_nonneg (hf _)])
          _ = _ := by rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_comm]
      have h := reverse_l2 huv hvv
      rw [hA (hit w) (observed_hit w),hil,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq (hf _)] at h
      exact h.trans_eq (integral_congr_ae ((ae_restrict_of_ae hq).mono fun σ hσ => by
        change q σ = _ at hσ
        rw [hσ,Pi.sub_apply])).symm
    _ = ∫ σ, ‖q σ‖^2 ∂ν.toMeasure := by
      let w : Row (∅ : Finset Bit) := fun _ => false
      have he := decompose (ν := ν) w t (Lp.memLp q).integrable_norm_pow'
      simpa only [hit,UniqueCFT.Entropy.cylinder_empty,Set.preimage_univ,Set.univ_inter,setIntegral_univ]
        using he.symm
    _ = _ := by
      change (∫ σ, ‖q σ‖^2 ∂ν.toMeasure) = ‖q‖^2
      simpa only [Lp.toLp_coeFn] using (norm_sq_toLp (Lp.memLp q)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end

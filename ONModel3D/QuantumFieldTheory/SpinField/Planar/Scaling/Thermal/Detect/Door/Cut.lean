module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutWard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
import Mathlib.Tactic.Ring

/-! Deleting the crossing bonds of an update region leaves its interior
with the free law, for every exterior configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

open Critical.Cut (crossing mem_crossing)
open scoped InnerProductSpace

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {F H : Observable}

theorem cancel_weight (Λ : Finset Site) (σ : SpinConfiguration 2) (η : Pattern 2 Λ) :
    tilt β (crossing Λ) (fillRegion Λ σ η) * ONModel3D.weight β Λ (fun x => (σ x).val) η =
      ONModel3D.weight β Λ 0 η := by
  let u := field Λ (fun x => (σ x).val) η
  let v := field Λ 0 η
  let f (e : LatticeBond) := β * bondValue 2 e (fillRegion Λ σ η)
  have hh : crossing Λ ⊆ incidentBonds Λ :=
    fun _ h => mem_incident.mpr ((mem_crossing.mp h).elim (fun h => .inl h.1) (fun h => .inr h.2))
  rw [tilt, bondTilt_apply]
  change Real.exp (-(∑ e ∈ crossing Λ, f e)) *
    Real.exp (β * ∑ e ∈ incidentBonds Λ, ⟪u e.1, u (target e)⟫_ℝ) =
      Real.exp (β * ∑ e ∈ incidentBonds Λ, ⟪v e.1, v (target e)⟫_ℝ)
  rw [← Real.exp_add]
  apply congrArg Real.exp
  rw [show crossing Λ = (incidentBonds Λ).filter (fun e => e ∈ crossing Λ) by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hh], Finset.sum_filter,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  rcases mem_incident.mp he with hx | hy
  · by_cases hy : target e ∈ Λ <;>
      simp [mem_crossing, hx, hy, u, v, f, field, fillRegion, bondValue_apply]
  · by_cases hx : e.1 ∈ Λ <;>
      simp [mem_crossing, hx, hy, u, v, f, field, fillRegion, bondValue_apply]

theorem average_cut_free (hf : Continuous F) (hs : DependsOn F (Λ : Set Site))
    (σ : SpinConfiguration 2) :
    gibbsAverage β Λ (fun τ => F τ * tilt β (crossing Λ) τ) σ =
      (∫ τ, F τ ∂(volumeLaw β Λ 0 (exterior 0)).toMeasure) *
        gibbsAverage β Λ (tilt β (crossing Λ)) σ := by
  have he (η : Pattern 2 Λ) : F (fillRegion Λ σ η) = F (fillRegion Λ (exterior 0) η) := by
    apply hs
    intro x hx
    simp only [fillRegion, dite_eq_left (show x ∈ Λ from hx)]
  have ha : (∫ τ, F τ ∂(volumeLaw β Λ 0 (exterior 0)).toMeasure) =
      finiteExpectation β Λ 0 (fun η => F (fillRegion Λ (exterior 0) η)) :=
    integral_volumeLaw β Λ 0 (exterior 0) ⟨F,hf⟩
  rw [gibbsAverage_finite (hf.fun_mul (continuous_tilt _)).measurable,
    gibbsAverage_finite (continuous_tilt _).measurable, ha]
  simp only [finiteExpectation, mul_assoc, cancel_weight, he]
  rw [← mul_div_assoc, div_mul_cancel₀ _ (StatisticalMechanics.partition_pos
    (N := 2) β Λ 0).ne']

/-- The spin law tilted by the crossing-bond deletion has independent
inside and outside readings, and its interior marginal is the free law. -/
theorem integral_cut_free (hν : Row β ν)
    (hf : Continuous F) (hs : DependsOn F (Λ : Set Site))
    (hh : Continuous H) (he : ∀ σ η, H (fillRegion Λ σ η) = H σ) :
    (∫ σ, F σ * H σ * factor β ν (crossing Λ) σ ∂ν.toMeasure) =
      (∫ τ, F τ ∂(volumeLaw β Λ 0 (exterior 0)).toMeasure) *
        ∫ σ, factor β ν (crossing Λ) σ * H σ ∂ν.toMeasure := by
  have hg := hν.gibbs
  have ht := IsBoundedObservable.of_continuous (continuous_tilt (β := β) (crossing Λ))
  have hu := integral_gibbsAverage_mul hg ((IsBoundedObservable.of_continuous hf).mul ht)
    (.of_continuous hh) he
  have hv := integral_gibbsAverage_mul hg ht (.of_continuous hh) he
  simp only [factor, ← mul_div_assoc, div_mul_eq_mul_div, integral_div]
  simp_rw [mul_right_comm (F _) (H _) (tilt β _ _)]
  rw [← hu, ← hv]
  simp only [average_cut_free hf hs, mul_assoc, integral_const_mul, mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door
end

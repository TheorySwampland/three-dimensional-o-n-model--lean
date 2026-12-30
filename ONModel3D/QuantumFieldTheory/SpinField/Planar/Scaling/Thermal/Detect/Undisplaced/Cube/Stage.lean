module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Palm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Cube.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Cube.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Cube.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Test

/-! Cutoff and insertion errors of one paired grid on the wall of a free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Displacement

variable (β) in
/-- The cutoff error is expressed per lattice site. -/
structure Cutoff (ν : Grid.Law) (r : ℕ) (E : Observable) (ρ a D q M : ℝ) : Prop where
  localize : InBox ν r E
  second : MemLp E 2 (freeCube β r).toMeasure
  bound : lpNorm E 2 (freeCube β r).toMeasure ≤ ρ * (D * M ^ q)
  small : (∫ σ, |E σ| ∂ν.toMeasure) ≤ ρ * (D * M ^ q * Real.exp (-(a * M)))

variable (β) in
/-- The Palm estimate is expressed per inserted point, before the
intensity factor and the internal and spatial projections. -/
structure PalmEstimate {Ξ : Type*} [MeasurableSpace Ξ] (π : Measure Ξ) (ν : Grid.Law)
    (r : ℕ) (X : Ξ → Site → Observable) (a D q M : ℝ) : Prop where
  plan : PlanBound β π ν r X (D * M ^ q)
  second : MemLp (mass r X) 2 (π.prod (freeCube β r).toMeasure)
  bound : lpNorm (mass r X) 2 (π.prod (freeCube β r).toMeasure) ≤ D * M ^ q
  small : (∫ ξ, wallReading β ν (total r (X ξ)) r ∂π) ≤ D * M ^ q * Real.exp (-(a * M))

variable {ν : Grid.Law} {r : ℕ} {γ c C ρ ρ' a D q M : ℝ} {E F : Observable}
    {Ξ Ξ' : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ξ']
    {π : Measure Ξ} {π' : Measure Ξ'} [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    {X : Ξ → Site → Observable} {Y : Ξ' → Site → Observable}

theorem Cutoff.prediction_le (he : Cutoff β ν r E ρ a D q M)
    (hw : Heat.Weights γ c C a D q M) (hp : ReverseAt β ν r γ c C)
    (hν : Row β ν) (hr : 0 < r) (hρ : 0 < ρ) :
    prediction β E r ≤ 2 * ρ * Real.exp (-(Heat.rate γ c a * M ^ γ)) := by
  refine (Heat.Weights.cutoff hw) hp hν hr hρ he.localize.measurable he.localize.dependsOn
    (he.localize.memLp.integrable (by norm_num)) he.second he.small ?_
  have h := he.bound
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    he.localize.measurable.aestronglyMeasurable] at h
  norm_num [Real.norm_eq_abs] at h
  rw [Real.sqrt_eq_rpow]
  exact h

theorem PalmEstimate.prediction_le (h : PalmEstimate β π ν r X a D q M)
    (hw : Heat.Weights γ c C a D q M) (hp : ReverseAt β ν r γ c C)
    (hν : Row β ν) (hr : 0 < r) (hρ : 0 < ρ) :
    prediction β (ρ • mean π (fun ξ => total r (X ξ))) r ≤
      2 * ρ * Real.exp (-(Heat.rate γ c a * M ^ γ)) := by
  have ht := h.plan.prediction_total hw hp hν hr one_pos h.second
    (by rw [one_mul]; exact h.bound) (by rw [one_mul]; exact h.small)
  rw [prediction_smul, abs_of_pos hρ]
  convert mul_le_mul_of_nonneg_left ht hρ.le using 1
  ring

theorem PalmEstimate.restored (h : PalmEstimate β π ν r X a D q M) (ρ : ℝ) :
    Measurable (ρ • mean π (fun ξ => total r (X ξ))) ∧
      Integrable (ρ • mean π (fun ξ => total r (X ξ))) (freeCube β r).toMeasure := by
  rw [← total_restore ρ h.plan.finite]
  refine ⟨?_, ?_⟩
  · change Measurable (fun σ => total r (restore π ρ X) σ)
    simp only [total, Finset.sum_apply]
    exact Finset.measurable_fun_sum _ fun _ hu => (h.plan.inBox ρ hu).measurable
  exact integrable_finsetSum' _ fun _ hu => h.plan.integrable_restore ρ hu

/-- The signs of the cutoff and Palm terms can be chosen independently.
The order here puts the finer cutoff first and its added column first. -/
theorem prediction_pair (hw : Heat.Weights γ c C a D q M)
    (hp : ReverseAt β ν r γ c C) (hν : Row β ν) (hr : 0 < r)
    (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (he : Cutoff β ν r E ρ a D q M) (hf : Cutoff β ν r F ρ' a D q M)
    (hx : PalmEstimate β π ν r X a D q M) (hy : PalmEstimate β π' ν r Y a D q M) :
    prediction β (E - F) r +
      prediction β (ρ • mean π (fun ξ => total r (X ξ)) -
        ρ' • mean π' (fun ξ => total r (Y ξ))) r ≤
      4 * (ρ + ρ') * Real.exp (-(Heat.rate γ c a * M ^ γ)) := by
  have h₁ := prediction_sub_le_of_integrable hr he.localize.measurable hf.localize.measurable
    (he.second.integrable (by norm_num)) (hf.second.integrable (by norm_num))
  have h₂ := prediction_sub_le_of_integrable hr (hx.restored ρ).1 (hy.restored ρ').1
    (hx.restored ρ).2 (hy.restored ρ').2
  refine (add_le_add h₁ h₂).trans ((add_le_add (add_le_add
    (he.prediction_le hw hp hν hr hρ) (hf.prediction_le hw hp hν hr hρ'))
    (add_le_add (hx.prediction_le hw hp hν hr hρ)
      (hy.prediction_le hw hp hν hr hρ'))).trans_eq ?_)
  ring

end

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

theorem PlanBound.mono {Ξ : Type*} [MeasurableSpace Ξ] {π : Measure Ξ} {ν : Grid.Law}
    {r : ℕ} {X : Ξ → Site → Observable} {H K : ℝ}
    (h : PlanBound β π ν r X H) (hle : H ≤ K) : PlanBound β π ν r X K :=
  ⟨h.nonneg.trans hle, h.measurable, h.finite, h.state, h.support, h.centered,
    h.reflect, h.free, h.mass_le.trans hle, h.sixth, h.sixth_le.trans hle⟩

namespace Nets
open Stress.Fixed.Construction.Mesh.Root.Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {M D q a : ℝ}

theorem palmEstimate (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ 4 * M)
    (he : Function.Even W.value) (hm : 1 ≤ M)
    (hD : jointPrice N.k W * 4 ^ 27 ≤ D) (hq : 27 ≤ q)
    (hs : (∫ ω, wallReading β ν (total r (N.changes W ν p b ω)) r ∂(N.palmLaw b).toMeasure) ≤
      D * M ^ q * Real.exp (-(a * M))) :
    PalmEstimate β (N.palmLaw b).toMeasure ν r (N.changes W ν p b) a D q M := by
  have h := ((Nets.planBound N) W hν hc p b hr hM he).mono (N.jointPrice_le W hm hD hq)
  obtain ⟨h₂, hle⟩ := (Nets.joint_mass_two N) W hν hc p b hr hM
    (μ := freeCube β r) (Or.inr ⟨r, le_rfl, rfl⟩)
  exact ⟨h, h₂, hle.trans (N.jointPrice_le W hm hD hq), hs⟩

end Nets

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root
end

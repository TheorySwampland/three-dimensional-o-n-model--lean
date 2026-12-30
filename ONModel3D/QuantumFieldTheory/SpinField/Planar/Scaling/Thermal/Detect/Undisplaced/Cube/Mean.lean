module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Cube.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Cube.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Wall
import ONModel3D.StatisticalMechanics.GibbsLimit
import Mathlib.MeasureTheory.Integral.Prod
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Predictions of the mean over a random plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction

section

variable {β : ℝ}

open StatisticalMechanics NonGaussian MeasureTheory ProbabilityTheory Filter

variable {r : ℕ} {d X : Observable}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem WallTest.le_reading (hd : WallTest r d) (hw : PreservesWall β ν r) (hX : Measurable X)
    (hi : Integrable X ν.toMeasure) :
    |∫ σ, X σ * d σ ∂ν.toMeasure| ≤ wallReading β ν X r := by
  have hf := hw.integrable hi
  have hh := hf.mul_bdd hd.measurable.aestronglyMeasurable (c := 1)
    (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hd.unit σ)
  rw [(WallTest.resample hd) hw hX hi, wallReading]
  refine abs_integral_le_integral_abs.trans (integral_mono hh.abs hf.abs ?_)
  intro σ
  change |gibbsAverage β (box (r - 1)) X σ * d σ| ≤ _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hd.unit σ)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root

section

variable {β : ℝ}

open Filter MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Ω → Observable} {r : ℕ} {g : Ω → ℝ}

theorem wallReading_mean_le {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hw : PreservesWall β ν r) (hr : 0 < r)
    (hF : Measurable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2))
    (hi : Integrable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2)
      (μ.prod ν.toMeasure))
    (hs : ∀ ω, DependsOn (F ω) (box r : Set Site))
    (hg : Integrable g μ) (hb : ∀ᵐ ω ∂μ, wallReading β ν (F ω) r ≤ g ω) :
    wallReading β ν (mean μ F) r ≤ ∫ ω, g ω ∂μ := by
  obtain ⟨d, hd, he⟩ := hw.test hr (mean_measurable hF) hi.integral_prod_right
    (mean_dependsOn hs)
  have hm : Measurable (fun p : Ω × SpinConfiguration 2 => d p.2) :=
    hd.measurable.comp measurable_snd
  have hI : Integrable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2 * d p.2)
      (μ.prod ν.toMeasure) :=
    hi.mul_bdd hm.aestronglyMeasurable (c := 1)
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hd.unit _)
  have hswap : (∫ σ, mean μ F σ * d σ ∂ν.toMeasure) =
      ∫ ω, ∫ σ, F ω σ * d σ ∂ν.toMeasure ∂μ := by
    rw [integral_integral_swap (f := fun ω σ => F ω σ * d σ) hI]
    simp_rw [integral_mul_const]
    rfl
  rw [he, hswap]
  refine integral_mono_ae hI.integral_prod_left hg ?_
  filter_upwards [hi.prod_right_ae, hb] with ω hiω hω
  have hf : Measurable (F ω) := hF.comp (measurable_const.prodMk measurable_id)
  exact (le_abs_self _).trans (((WallTest.le_reading hd) hw hf hiω).trans hω)

end

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ}
    {γ c C a D q M U : ℝ}

theorem prediction_mean_of_wall
    (hw : Heat.Weights γ c C a D q M)
    (hp : ReverseAt β ν r γ c C) (hν : Row β ν)
    (hr : 0 < r) (hU : 0 < U)
    (hF : Measurable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2))
    (hi : Integrable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2) (μ.prod ν.toMeasure))
    (hQ : MemLp (fun p : Ω × SpinConfiguration 2 => F p.1 p.2) 2
      (μ.prod (freeCube β r).toMeasure))
    (hs : ∀ ω, DependsOn (F ω) (box r : Set Site))
    (hsmall : (∫ ω, wallReading β ν (F ω) r ∂μ) ≤ U * (D * M ^ q * Real.exp (-(a * M))))
    (hsq : Real.sqrt (∫ ω, ∫ σ, F ω σ ^ 2 ∂(freeCube β r).toMeasure ∂μ) ≤ U * (D * M ^ q)) :
    prediction β (mean μ F) r ≤ 2 * U * Real.exp (-(Heat.rate γ c a * M ^ γ)) := by
  have hP := preservesWall_state hν r
  have hle := wallReading_mean_le hP hr hF hi hs
    (wallReading_integrable hP hr hF hi hs) (.of_forall fun _ => le_rfl)
  exact (Heat.Weights.prediction hw) hp hν hr hU (mean_measurable hF) (mean_dependsOn hs)
    hi.integral_prod_right (mean_memLp hF hQ) (hle.trans hsmall)
    ((Real.sqrt_le_sqrt (mean_second_le hF hQ)).trans hsq)

end

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {π : Measure Ξ} [IsProbabilityMeasure π]
    {ν : Grid.Law} {r : ℕ} {X : Ξ → Site → Observable}
    {γ c C a D q M U H : ℝ}

theorem PlanBound.prediction_total (h : PlanBound β π ν r X H)
    (hw : Heat.Weights γ c C a D q M)
    (hp : ReverseAt β ν r γ c C) (hν : Row β ν)
    (hr : 0 < r) (hU : 0 < U)
    (hQ : MemLp (mass r X) 2 (π.prod (freeCube β r).toMeasure))
    (hq : lpNorm (mass r X) 2 (π.prod (freeCube β r).toMeasure) ≤ U * (D * M ^ q))
    (hsmall : (∫ ξ, wallReading β ν (total r (X ξ)) r ∂π) ≤
      U * (D * M ^ q * Real.exp (-(a * M)))) :
    prediction β (mean π (fun ξ => total r (X ξ))) r ≤
      2 * U * Real.exp (-(Heat.rate γ c a * M ^ γ)) := by
  let F := fun p : Ξ × SpinConfiguration 2 => total r (X p.1) p.2
  have hm : Measurable F := by
    simp only [F, total, Finset.sum_apply]
    exact Finset.measurable_fun_sum _ h.measurable
  have hi : Integrable F (π.prod ν.toMeasure) := by
    simp only [F, total, Finset.sum_apply]
    exact integrable_finsetSum _ fun u hu => (h.state u hu).integrable (by norm_num)
  have hs (ξ : Ξ) : DependsOn (total r (X ξ)) (box r : Set Site) := by
    intro σ τ he
    simp only [total, Finset.sum_apply]
    exact Finset.sum_congr rfl fun u hu => h.support u hu ξ he
  have hle (p) : ‖F p‖ ≤ mass r X p := by
    simpa only [F, total, Finset.sum_apply, mass, Real.norm_eq_abs] using
      norm_sum_le (box r) (fun u => X p.1 u p.2)
  have hL : MemLp F 2 (π.prod (freeCube β r).toMeasure) :=
    hQ.mono' hm.aestronglyMeasurable (.of_forall hle)
  refine prediction_mean_of_wall hw hp hν hr hU hm hi hL hs hsmall ?_
  have hlt : lpNorm F 2 (π.prod (freeCube β r).toMeasure) ≤ U * (D * M ^ q) :=
    (lpNorm_mono_real hQ hle).trans hq
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable] at hlt
  norm_num [Real.norm_eq_abs] at hlt
  rw [Real.sqrt_eq_rpow, ← integral_prod _ hL.integrable_sq]
  exact hlt

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root
end

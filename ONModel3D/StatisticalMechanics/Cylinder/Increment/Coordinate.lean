module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Packet

/-! The connected spin two-point kernel is the trace of the component covariances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

variable {M : ℕ} {c : ℝ}

open PhaseDiagram
open FixedCenter.Large (prismMap)
variable {ν : ProbabilityMeasure (SpinConfiguration N)}

open Stiffness (HasSymbol HasSpinAmplitude IsPhase IsScaleRegular spinKernel zone momentumSq)
open Stiffness.Ward (Reads)

variable {K : Site → ℝ} {F : Stiffness.Momentum → ℂ}

def axis (i : Fin N) : SpinSpace N := EuclideanSpace.single i (1:ℝ)

theorem axis_inner (i : Fin N) (v : SpinSpace N) : ⟪axis i, v⟫_ℝ = v i := by
  simp [axis,EuclideanSpace.inner_single_left]

theorem mean_coordinate (hν : IsTranslationInvariant ν) (i : Fin N) (x : Site) :
    (∫ σ, (σ x).val i ∂ν.toMeasure) = magnetization ν i := by
  have hc : Continuous fun σ : SpinConfiguration N => (σ 0).val i :=
    (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).comp (continuous_spin N 0)
  have h := integral_translate x ν hc
  rw [(translationInvariant_iff _).mp hν x] at h
  rw [magnetization_apply,h]
  simp only [StatisticalMechanics.shift,add_zero]

theorem axis_kernel (hν : IsTranslationInvariant ν) (i : Fin N) (x : Site) :
    spinKernel ν (axis i) (axis i) x =
      (∫ σ, (σ 0).val i * (σ x).val i ∂ν.toMeasure) - (magnetization ν i)^2 := by
  let f (y : Site) (σ : SpinConfiguration N) := (σ y).val i
  let a := magnetization ν i
  have hc (y : Site) : Continuous (f y) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).comp (continuous_spin N y)

  have hi (y : Site) : Integrable (f y) ν.toMeasure :=
    (hc y).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => f 0 σ * f x σ) ν.toMeasure :=
    ((hc 0).mul (hc x)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk : Integrable (fun σ => a * (f 0 σ + f x σ - a)) ν.toMeasure :=
    (((hi _).add (hi _)).sub (integrable_const _)).const_mul _
  have hs : Integrable (fun σ => f 0 σ + f x σ) ν.toMeasure := (hi 0).add (hi x)
  have he (σ : SpinConfiguration N) :
      ⟪axis i, (σ 0).val - magnetization ν⟫_ℝ * ⟪axis i, (σ x).val - magnetization ν⟫_ℝ =
        f 0 σ * f x σ - a * (f 0 σ + f x σ - a) := by
    simp only [axis_inner,PiLp.sub_apply,f,a]
    ring
  unfold spinKernel
  simp_rw [he]
  rw [integral_sub hj hk, integral_const_mul, integral_sub hs (integrable_const a),
    integral_add (hi 0) (hi x), integral_const,probReal_univ,one_smul]
  simp only [f,a,mean_coordinate hν]
  ring

theorem trace_kernel (hν : IsTranslationInvariant ν) :
    (fun x => ∑ i : Fin N, spinKernel ν (axis i) (axis i) x) = connected ν := by
  funext x
  simpa only [lag_coordinate hν,axis_kernel hν,connected] using sum_lag_coordinate hν x

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end

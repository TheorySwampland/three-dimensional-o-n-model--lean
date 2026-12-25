module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Axial

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Layer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Start
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Posterior

/-! Continuity, centering and reflection of the scaled fields and Appell tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
open Table.Partition

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : ℤ}
  {R f : ℕ} {J : Type}

theorem reflect_eq (p : ℤ) (x : Site) : reflect p x = (Normal.axis 0).mirror (2*p) x := by
  have he := Current.sub_mirror x 0 (2*p)
  rw [← sub_sub_cancel x ((Normal.axis 0).mirror (2*p) x), he]
  funext c
  fin_cases c <;> simp [reflect]
  ring

theorem continuous_flip (p : ℤ) : Continuous (flip (N := N) p) :=
  continuous_pi fun x => continuous_apply (reflect p x)

theorem flip_preserving (hr : IsReflectionPositiveState ν.toMeasure) (p : ℤ) :
    MeasurePreserving (flip p) ν.toMeasure ν.toMeasure := by
  have he : flip (N := N) p = fun σ => σ ∘ (Normal.axis 0).mirror (2*p) :=
    funext fun σ => funext fun x => congrArg σ (reflect_eq p x)
  rw [he]
  exact (Normal.axis 0).mirror_preserving hr _

theorem state_one (ν : ProbabilityMeasure (SpinConfiguration N)) :
    state ν.toMeasure (fun _ => 1) = 1 := by simp [state]

theorem signal_mean (hs : IsSpinSymmetric ν) (x : Site) :
    state ν.toMeasure (signalAt i j ν R x) = 0 := by
  unfold state signalAt
  rw [integral_div, Cumulant.Model.amp_mean hs, zero_div]

theorem signal_linear (x : J → Site) :
    Linear (state ν.toMeasure) (fun a => signalAt i j ν R (x a)) := by
  intro s c
  unfold state
  refine (integral_finsetSum _ ?_).trans (sum_congr rfl fun A _ => integral_mul_const _ _)
  intro A _
  exact ((continuous_finsetProd A fun a _ => signal_continuous i j ν R (x a)).mul_const
    (c A)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem signal_reflect_cumulant [DecidableEq J] (hr : IsReflectionPositiveState ν.toMeasure)
    (x : J → Site) (A : Finset J) :
    Tensor.cumulant (state ν.toMeasure) (fun a => signalAt i j ν R (reflect p (x a))) A =
      Tensor.cumulant (state ν.toMeasure) (fun a => signalAt i j ν R (x a)) A := by
  refine sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun B _ => ?_)
  exact Ratio.Trace.Shift.integral_preserving (flip_preserving hr p)
    (continuous_finsetProd B fun a _ => signal_continuous i j ν R (x a))

theorem appell_reflect (hr : IsReflectionPositiveState ν.toMeasure)
    (x : Fin f → Site) (σ : SpinConfiguration N) :
    appellAt i j ν R (fun a => reflect p (x a)) σ = appellAt i j ν R x (flip p σ) := by
  have he := funext (signal_reflect_cumulant (i := i) (j := j) (R := R) (p := p) hr x)
  rw [appellAt, appellAt, Tensor.appell, Tensor.appell, he]
  rfl

theorem appell_continuous (x : Fin f → Site) : Continuous (appellAt i j ν R x) := by
  unfold appellAt Tensor.appell Tensor.corrected
  exact continuous_finsetSum _ fun A _ => (continuous_finsetProd A fun a _ =>
    signal_continuous i j ν R (x a)).mul_const _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end

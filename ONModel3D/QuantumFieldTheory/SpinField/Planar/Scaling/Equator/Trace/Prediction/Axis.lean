module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction

/-! # Time-axis reflection as the shell mirror

A signed coordinate permutation moves the time direction to the
negative third direction. This also preserves the exact prediction
radius in the finite free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress (direction)
open Stress.Fixed
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation axisReflection)

def axis (i : Fin 3) : Site → Site :=
  signedPermutation (Equiv.swap i 2) (direction ∘ fun _ => false)

def turn (i : Fin 3) (X : Observable) : Observable := fun σ => X (σ ∘ axis i)

theorem axis_flip (i : Fin 3) (h : ℕ) (x : Site) :
    axisReflection 2 (2*h) (axis i x) = axis i (axisReflection i (-(2*(h:ℤ))) x) := by
  funext j
  have he : Equiv.swap i 2 j = i ↔ j = 2 := by
    constructor
    · intro hj
      exact (Equiv.swap i 2).injective (hj.trans (Equiv.swap_apply_right i 2).symm)
    · rintro rfl
      exact Equiv.swap_apply_right _ _
  by_cases hj : j = 2
  · subst j
    simp [axis,signedPermutation,direction,axisReflection,add_comm]
  have hk := mt he.mp hj
  simp [axis,signedPermutation,direction,axisReflection,hj,hk]

theorem turn_bounded (i : Fin 3) {X : Observable} (hx : IsBoundedObservable X) :
    IsBoundedObservable (turn i X) := hx.reindex _

theorem turn_support (i : Fin 3) {X : Observable} {R : ℕ}
    (hx : DependsOn X (box R : Set Site)) : DependsOn (turn i X) (box R : Set Site) :=
  fun _ _ h => hx fun x hx' => h (axis i x)
    (signedPermutation_mem_box (Equiv.swap i 2) (fun _ => false) hx')

theorem turn_prediction (i : Fin 3) (X : Observable) (r : ℕ) :
    prediction (turn i X) r = prediction X r :=
  prediction_signedPermutation X r (Equiv.swap i 2) (fun _ => false)

theorem turn_integral (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3)
    {X : Observable} (hx : Measurable X) (h : ℕ) :
    (∫ σ, turn i X σ * turn i X (σ ∘ axisReflection 2 (2*h)) ∂ν.toMeasure) =
      ∫ σ, X σ * X (σ ∘ axisReflection i (-(2*(h:ℤ)))) ∂ν.toMeasure := by
  have hm : Measurable fun σ : SpinConfiguration 2 => σ ∘ axisReflection i (-(2*(h:ℤ))) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have he := integral_signedPermutation (Threshold.reflected hν).1.cubic
    (Equiv.swap i 2) (fun _ => false) (hx.mul (hx.comp hm))
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) he
  change X (σ ∘ axis i) * X ((σ ∘ axisReflection 2 (2*h)) ∘ axis i) =
    X (σ ∘ axis i) * X ((σ ∘ axis i) ∘ axisReflection i (-(2*(h:ℤ))))
  exact congrArg (fun g => X (σ ∘ axis i) * X g)
    (funext fun x => congrArg σ (axis_flip i h x))

theorem mirror_square (hν : IsFreeBoundaryState betaChi ν) {X : Mirror ν} {i : Fin 3}
    (hi : X.axis = Normal.axis i) (hx : (∫ σ, X.trace.value σ ∂ν.toMeasure) = 0)
    {k h : ℕ} (hk : X.level - k = -(2*(h:ℤ))) :
    X.trace.square k = Shell.mirror ν (turn i X.trace.value) h ^ 2 := by
  have ht : X.trace.square k =
      ∫ σ, X.trace.value σ * X.trace.value (σ ∘ axisReflection i (-(2*(h:ℤ)))) ∂ν.toMeasure := by
    have hm := X.axis.mirror_preserving (Threshold.reflected hν).1 (X.level-k)
    have hv : MemLp (fun σ => X.trace.value (σ ∘ X.axis.mirror (X.level-k))) 2 ν.toMeasure :=
      X.trace.regular.memLp.comp_measurePreserving hm
    have hg : X.axis.mirror (X.level-k) = axisReflection i (-(2*(h:ℤ))) := by
      rw [hi,hk,Normal.axis_mirror]
      rfl
    rw [Side.square,Side.covariance,Normal.pair,
      ProbabilityTheory.covariance_eq_sub X.trace.regular.memLp hv,hx,zero_mul,sub_zero]
    simp only [Pi.mul_apply,hg]
  rw [Shell.mirror,turn_integral hν i X.trace.regular.measurable,← ht,
    Real.sq_sqrt (X.trace.nonneg hν k)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end

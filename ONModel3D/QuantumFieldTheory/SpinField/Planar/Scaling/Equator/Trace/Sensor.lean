module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Word
public import ONModel3D.StatisticalMechanics.Translation
import Mathlib.Tactic.Ring

/-! A finite observation uses one centered, translated spin tensor
and a finite set of sampling sites. The Jacobian of the shear can be
evaluated without constructing any continuum operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Critical MeasureTheory ConformalFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open StatisticalMechanics (shift)

structure Sensor where
  sites : Finset Site
  value : Fin 3 → Fin 3 → C(SpinConfiguration 2, ℝ)
  symmetric : ∀ i j, value i j = value j i
  traceless : ∑ i, value i i = 0

/-- The actual magnetic word on one configuration. -/
def Word.sample (w : Word) (S : LatticeFamily) (z : Spacing → Spacing) (a : Spacing)
    (σ : SpinConfiguration 2) : ℝ :=
  ∏ i, (z a).val * S a σ (componentTest (w.label i) (w.test i))

namespace Sensor

variable (T : Sensor) (ν : Collision.State) (S : LatticeFamily) (z : Spacing → Spacing)
    (a : Spacing) (w : Word)

/-- Center before translating the spin configuration. -/
def localValue (x : Site) (σ : SpinConfiguration 2) (i j : Fin 3) : ℝ :=
  T.value i j (shift x σ) - ∫ τ, T.value i j τ ∂ν.toMeasure

theorem symmetric_local (x : Site) (σ : SpinConfiguration 2) (i j : Fin 3) :
    T.localValue ν x σ i j = T.localValue ν x σ j i := by
  rw [localValue, localValue, T.symmetric i j]

theorem traceless_local (x : Site) (σ : SpinConfiguration 2) :
    ∑ i, T.localValue ν x σ i i = 0 := by
  have ht (τ : SpinConfiguration 2) : ∑ i, T.value i i τ = 0 := by
    simpa only [ContinuousMap.sum_apply, ContinuousMap.zero_apply] using
      congrArg (fun g : C(SpinConfiguration 2, ℝ) => g τ) T.traceless
  have hi (i : Fin 3) : Integrable (T.value i i) ν.toMeasure :=
    (T.value i i).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [localValue, Finset.sum_sub_distrib]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp [ht]

def diagonal : ℝ :=
  ∫ σ, w.sample S z a σ * a.val ^ 3 *
    ∑ x ∈ T.sites, w.move.weight (latticePoint a.val x) * T.localValue ν x σ 0 0 ∂ν.toMeasure

def pairing : ℝ :=
  ∫ σ, w.sample S z a σ * a.val ^ 3 *
    ∑ x ∈ T.sites, ∑ i, ∑ j,
      T.localValue ν x σ i j *
        Motion.slope w.move.shear a.val (latticePoint a.val x) i j ∂ν.toMeasure

theorem pairing_eq : T.pairing ν S z a w = -3 * T.diagonal ν S z a w := by
  rw [pairing, diagonal, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have he (x : Site) := Motion.contraction a.property.ne' w.move (latticePoint a.val x)
    (T.symmetric_local ν x σ) (T.traceless_local ν x σ)
  simp only [he, mul_assoc, ← Finset.mul_sum]
  ring

theorem drift_eq :
    w.drift (law ν S z a) (T.diagonal ν S z a w) =
      Lattice.insert (law ν S z a) w.label w.test (w.move.slide ∘ w.test) -
        T.pairing ν S z a w := by
  rw [Word.drift, pairing_eq]
  ring

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end

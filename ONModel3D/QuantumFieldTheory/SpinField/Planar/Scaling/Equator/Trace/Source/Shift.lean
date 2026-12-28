module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Estimate

/-! The scalar reading at any lattice point is the same translated
spin observable. Taking its mixed moment commutes with the spatial
ray sum, with exactly one cell volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Stencil

open Critical Difference MeasureTheory Source
open Collision (State)
open StatisticalMechanics (shift)

variable (T : Stencil) (ν : State) (R : ℕ) (x : Site)

theorem tensor_shift (σ : SpinConfiguration 2) (i j : Fin 3) (y : Site) :
    T.tensor ν (shift x σ) i j y = T.tensor ν σ i j (x + y) := by
  have he : shift y (shift x σ) = shift (x + y) σ := by
    funext u
    simp [shift, add_assoc]
  simp only [tensor, Sensor.localValue, he]

theorem scalar_shift (σ : SpinConfiguration 2) :
    T.scalar ν R (shift x σ) = Difference.scalar (flux (T.tensor ν σ)) 1 R x := by
  have ha (r : ℕ) : x + middle 1 r 0 = middle 1 r x := by
    simp only [middle, endPoint, zero_add, add_assoc]
  simp only [scalar, Difference.scalar, primitive, flux, divergence, delta, tensor_shift,
    ← add_assoc, ← add_sub_assoc, ha]

variable {S : LatticeFamily} (z : Spacing → Spacing) (a : Spacing) (w : Word)

theorem mixed (hS : IsRawField S) :
    Difference.scalar (flux (correlation ν S z a w T.toSensor)) 1 R x =
      ∫ σ, w.sample S z a σ * a.val ^ 3 * T.scalar ν R (shift x σ) ∂ν.toMeasure := by
  let f (i : Fin 3) (y : Site) := Source.value ν S z a w T.toSensor i 1 y
  have hi (i : Fin 3) (y : Site) : Integrable (f i y) ν.toMeasure :=
    integrable_value ν z a w T.toSensor hS i 1 y
  let g (y : Site) (σ : SpinConfiguration 2) :=
    ∑ i, (f i (y + step i) σ - f i (y - step i) σ)
  have hg (y : Site) : Integrable (g y) ν.toMeasure :=
    integrable_finsetSum _ fun i _ => (hi i _).sub (hi i _)
  have he (y : Site) : flux (correlation ν S z a w T.toSensor) 1 y =
      ∫ σ, g y σ ∂ν.toMeasure := by
    unfold g
    have hd (i : Fin 3) : Integrable
        (fun σ => f i (y + step i) σ - f i (y - step i) σ) ν.toMeasure :=
      (hi i _).sub (hi i _)
    rw [integral_finsetSum _ fun i _ => hd i]
    unfold flux divergence delta correlation
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (integral_sub (hi i (y + step i)) (hi i (y - step i))).symm
  simp only [Difference.scalar, primitive, he]
  rw [← integral_finsetSum _ (fun r _ => hg (middle 1 r x)), ← integral_neg,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [scalar_shift, Difference.scalar, primitive, flux, divergence, delta, tensor,
    g, f, Source.value, ← mul_sub, ← Finset.mul_sum]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Stencil
end

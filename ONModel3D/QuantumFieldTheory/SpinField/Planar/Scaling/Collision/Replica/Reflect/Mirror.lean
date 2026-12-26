module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift

/-! Simultaneous reflection preserves the product state at every lattice offset. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect

open MeasureTheory NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped ComplexConjugate

variable {ν : State}

theorem continuous_flip (i : Fin 3) (k : ℤ) :
    Continuous (fun σ : SpinConfiguration 2 => σ ∘ axisReflection i k) :=
  continuous_pi fun x => continuous_apply (axisReflection i k x)

theorem flip_involutive (i : Fin 3) (k : ℤ) :
    Function.Involutive (fun σ : SpinConfiguration 2 => σ ∘ axisReflection i k) := by
  intro σ
  funext x
  simp [axisReflection]

theorem flip_preserving (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (k : ℤ) :
    MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ axisReflection i k)
      ν.toMeasure ν.toMeasure := by
  have hr := (Threshold.reflected hν).1
  exact Critical.HasCubicSymmetry.axis (ν := ν) hr.cubic hr.stationary i k

theorem continuous_mirror (i : Fin 3) (k : ℤ) : Continuous (mirror i k) :=
  ((continuous_flip i k).comp continuous_fst).prodMk ((continuous_flip i k).comp continuous_snd)

theorem mirror_involutive (i : Fin 3) (k : ℤ) : Function.Involutive (mirror i k) :=
  fun z => Prod.ext (flip_involutive i k z.1) (flip_involutive i k z.2)

@[simp] theorem mirror_mirror (i : Fin 3) (k : ℤ) (z : Pair) :
    mirror i k (mirror i k z) = z :=
  mirror_involutive i k z

theorem mirror_preserving (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (k : ℤ) :
    MeasurePreserving (mirror i k) (ν.toMeasure.prod ν.toMeasure) (ν.toMeasure.prod ν.toMeasure) :=
  (flip_preserving hν i k).prod (flip_preserving hν i k)

theorem integral_mirror {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (k : ℤ) (F : Pair → E) :
    (∫ z, F (mirror i k z) ∂ν.toMeasure.prod ν.toMeasure) =
      ∫ z, F z ∂ν.toMeasure.prod ν.toMeasure := by
  have h := mirror_preserving hν i k
  let e : Pair ≃ᵐ Pair :=
    ⟨Function.Involutive.toPerm (mirror i k) (mirror_involutive i k), h.measurable, h.measurable⟩
  exact h.integral_comp e.measurableEmbedding F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect

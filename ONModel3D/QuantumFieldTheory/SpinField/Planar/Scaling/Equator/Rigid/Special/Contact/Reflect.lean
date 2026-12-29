module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center

/-! # Reflection of the centered spin and tensor insertions

The lattice reflection acts on all marked spins and the tensor center
together. Reindexing the full configuration by its own inverse allows
the transport identity for every cubically covariant representative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian MeasureTheory Stress.Fixed
open Selection.Observation.Estimate
open Stress.Fixed.Construction.Displacement.Odd (Parity)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveConfig

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {U : Discrete.Raw}

theorem integral_flip (hν : IsFreeBoundaryState betaChi ν) (g : SpinConfiguration 2 → ℝ) :
    (∫ σ, g (σ ∘ flip) ∂ν.toMeasure) = ∫ σ, g σ ∂ν.toMeasure := by
  have h : MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ flip) ν.toMeasure ν.toMeasure := by
    unfold flip
    rw [(Parity.axial 0).reindex]
    refine (Threshold.reflected hν).1.cubic _ _ fun i => ?_
    simp only [Function.comp_apply]
    cases !((Parity.axial 0).flip i) <;> simp [Stress.direction]
  let e : SpinConfiguration 2 ≃ᵐ SpinConfiguration 2 :=
    ⟨⟨fun σ => σ ∘ flip,fun σ => σ ∘ flip,
        fun σ => funext fun y => congrArg σ (flip_involutive y),
        fun σ => funext fun y => congrArg σ (flip_involutive y)⟩,
      h.measurable,h.measurable⟩
  exact h.integral_comp e.measurableEmbedding g

theorem spin_reflect (hν : IsFreeBoundaryState betaChi ν)
    (l : Fin n → Fin 2) (x : Fin n → Site) :
    spinMoment ν l (flip ∘ x) = spinMoment ν l x :=
  integral_flip hν (fun σ => ∏ j, (σ (x j)).val (l j))

theorem tensor_flip (hU : CubicTensor U) (σ : SpinConfiguration 2) (i j : Fin 3) :
    U (σ ∘ flip) i j = sign i * sign j * U σ i j := by
  have he (k : Fin 3) : (Stress.direction (!((Parity.axial 0).flip k)) : ℝ) = sign k := by
    by_cases hk : k = 0 <;> simp [Stress.direction,Parity.axial,sign,hk]
  unfold flip
  rw [(Parity.axial 0).reindex,hU]
  simp only [Equiv.refl_symm,Equiv.refl_apply,he]

theorem moment_reflect (hν : IsFreeBoundaryState betaChi ν) (hU : CubicTensor U)
    (l : Fin n → Fin 2) (x : Fin n → Site) (i j : Fin 3) (y : Site) :
    Discrete.moment ν l (flip ∘ x) (fun σ => U σ i j) (flip y) =
      sign i * sign j * Discrete.moment ν l x (fun σ => U σ i j) y := by
  have he (σ : SpinConfiguration 2) :
      moveConfig (flip y) (σ ∘ flip) = moveConfig y σ ∘ flip := by
    funext z
    change σ (flip (flip y+z)) = σ (y+flip z)
    rw [flip_add,flip_involutive y]
  rw [Discrete.moment,Discrete.moment,← integral_const_mul]
  refine (integral_flip hν (fun σ => U (moveConfig (flip y) σ) i j *
    ∏ k, (σ (flip (x k))).val (l k))).symm.trans ?_
  simp only [Function.comp_apply,flip_involutive _,he,tensor_flip hU,mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

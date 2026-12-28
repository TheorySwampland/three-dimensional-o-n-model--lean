module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Matching
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Triangle

/-!
# Odd projection for one internal coordinate

The spin flip preserves the infinite-volume free state and commutes
with every lattice mirror. Taking the odd part is contractive for
both the second moment and the reflection seminorm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction StatisticalMechanics StatisticalMechanics.PhaseDiagram Stiffness
open NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}
    {r d n : ℕ} {C : ℝ} {P : Poly r}

namespace Parity

def flip (a : Fin 2) : SpinConfiguration 2 ≃ₜ SpinConfiguration 2 :=
  rotateConfig (Generator.flip (N := 2) a)

def oddPart (a : Fin 2) (X : Observable) : Observable :=
  (1/2 : ℝ) • (X - X ∘ flip a)

theorem preserving (hν : IsFreeBoundaryState betaChi ν) (a : Fin 2) :
    MeasurePreserving (flip a) ν.toMeasure ν.toMeasure :=
  ⟨(flip a).measurable, congrArg ProbabilityMeasure.toMeasure
    (rotate_free (Generator.flip (N := 2) a) hν)⟩

theorem mirror_flip (hν : IsFreeBoundaryState betaChi ν) (a : Fin 2) (X : Observable) (n : ℕ) :
    Shell.mirror ν (X ∘ flip a) n = Shell.mirror ν X n :=
  congrArg Real.sqrt ((preserving hν a).integral_comp (flip a).measurableEmbedding
    (fun σ => X σ * X (σ ∘ axisReflection 2 (2 * n))))

theorem mirror_le (hν : IsFreeBoundaryState betaChi ν) (hX : Continuous X)
    (hx : DependsOn X (box r : Set Site)) (hr : r ≤ n) (a : Fin 2) :
    Shell.mirror ν (oddPart a X) n ≤ Shell.mirror ν X n := by
  have hY : Continuous (X ∘ flip a) := hX.comp (flip a).continuous
  have hy : DependsOn (X ∘ flip a) (box r : Set Site) := by
    intro σ τ h
    apply hx
    intro x hm
    exact congrArg (rotateSpin (Generator.flip (N := 2) a)) (h x hm)
  have hh := Shell.mirror_sub_le hν hX.measurable (hX.memLp_of_hasCompactSupport
    (.of_compactSpace _)) hx hY.measurable (hY.memLp_of_hasCompactSupport
    (.of_compactSpace _)) hy hr
  rw [mirror_flip hν] at hh
  rw [oddPart, Shell.mirror_smul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [hh]

theorem square_le (hν : IsFreeBoundaryState betaChi ν) (hX : Continuous X) (a : Fin 2) :
    (∫ σ, |oddPart a X σ| ^ 2 ∂ν.toMeasure) ≤ ∫ σ, |X σ| ^ 2 ∂ν.toMeasure := by
  have hY : Continuous (X ∘ flip a) := hX.comp (flip a).continuous
  have hh : Continuous (oddPart a X) := continuous_const.smul (hX.sub hY)
  have h₁ : Integrable (fun σ => |X σ| ^ 2) ν.toMeasure := (hX.abs.pow 2).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have h₂ : Integrable (fun σ => |(X ∘ flip a) σ| ^ 2) ν.toMeasure := (hY.abs.pow 2).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  calc
    _ ≤ ∫ σ, (|X σ| ^ 2 + |(X ∘ flip a) σ| ^ 2) / 2 ∂ν.toMeasure := by
      refine integral_mono ((hh.abs.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((h₁.add h₂).div_const 2) fun σ => ?_
      simp only [oddPart, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Function.comp_apply, sq_abs]
      nlinarith only [sq_nonneg (X σ + X (flip a σ))]
    _ = _ := by
      rw [integral_div, integral_add h₁ h₂]
      have h := (preserving hν a).integral_comp (flip a).measurableEmbedding
        (fun σ => |X σ| ^ 2)
      simp only [Function.comp_apply] at h ⊢
      rw [h]
      ring

end Parity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end

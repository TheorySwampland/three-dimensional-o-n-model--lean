module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WaveSymmetry
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallRotation

/-! The two functionals in continuity/small.md, lines 43–58, and
embedding/association/harmonic.md, lines 47–57. The stabilizer fixes both
the one-site mean and the wave pairing with the longitudinal coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory Longitudinal StatisticalMechanics.PhaseDiagram PolynomialField
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {x y : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {E : (Spin N → ℝ) →ₗ[ℝ] ℝ}

def longitudinal (W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)) (x : Fin N) :
    (Spin N → ℝ) →ₗ[ℝ] ℝ where
  toFun F := ⟪W F, W (axisValue x)⟫_ℝ
  map_add' F G := by rw [map_add, inner_add_left]
  map_smul' c F := by rw [map_smul, real_inner_smul_left, RingHom.id_apply, smul_eq_mul]

theorem longitudinal_apply (W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)) (x : Fin N)
    (F : Spin N → ℝ) : longitudinal W x F = ⟪W F, W (axisValue x)⟫_ℝ := rfl

theorem longitudinal_one (hw : HasWave (encode N) ν W) (x : Fin N) :
    longitudinal W x 1 = 0 := by
  have h₁ : W 1 = 0 := hw.const 1
  rw [longitudinal_apply, h₁, inner_zero_left]

theorem invariant_longitudinal (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hβ : 0 < β) : Invariant x (longitudinal W x) := by
  intro U hu F hF
  have he : axisValue x ∘ rotateSpin U = axisValue x := funext fun s => hu s.val
  have h := hw.inner_stabilizer hν hβ U hu hF ((degree_axisValue x).mono (by decide))
  rw [he] at h
  exact h

theorem invariant_mean (hν : Face.IsMaximal β x ν) (hβ : 0 < β)
    (hE : ∀ F, Continuous F → E F = axisMean ν F) : Invariant x E := by
  intro U hu F hF
  have hr := rotateConfig_measurePreserving U ν
  rw [axis_stabilizer hν hβ U hu] at hr
  rw [hE _ (hF.rotate U).isPolynomial.continuous, hE F hF.isPolynomial.continuous]
  exact hr.integral_comp (rotateConfig U).measurableEmbedding (fun σ => F (σ 0))

theorem a₂_pos (hν : Face.IsMaximal β x ν) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y)
    (hE : ∀ F, Continuous F → E F = axisMean ν F) :
    0 < a₂ E (axisValue x) (axisValue y) := by
  have hx := (degree_axisValue x).isPolynomial.continuous
  have hy := (degree_axisValue y).isPolynomial.continuous
  rw [a₂, hE _ ((hx.pow 2).sub (hy.pow 2))]
  exact harmonic_two_pos hν hβ hm hxy

theorem a₄_pos (hν : Face.IsMaximal β x ν) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y)
    (hE : ∀ F, Continuous F → E F = axisMean ν F) :
    0 < a₄ E (axisValue x) (axisValue y) := by
  have hx := (degree_axisValue x).isPolynomial.continuous
  have hy := (degree_axisValue y).isPolynomial.continuous
  have hc : Continuous (axisValue x ^ 4 - (6 : ℝ) • (axisValue x ^ 2 * axisValue y ^ 2) +
      axisValue y ^ 4) :=
    ((hx.pow 4).sub (((hx.pow 2).mul (hy.pow 2)).const_smul _)).add (hy.pow 4)
  rw [a₄, hE _ hc]
  exact harmonic_four_pos hν hβ hm hxy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end

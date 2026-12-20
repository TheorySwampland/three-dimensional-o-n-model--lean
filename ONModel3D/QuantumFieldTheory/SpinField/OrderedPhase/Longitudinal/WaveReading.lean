module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.PolynomialControl
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Direction

/-! Scalar readings of an encoded spin. The additive constant disappears
in the centered field, also for the constant relations among the four
tensor levels. See longitudinal-zero/short.md, lines 7–11. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open Critical (RealTest)
open PolynomialField

variable {N M : ℕ+} {Q : Spin N → Spin M} {ν : ProbabilityMeasure (SpinConfiguration N)}

def affineReading (Q : Spin N → Spin M) : ℝ × SpinSpace M →ₗ[ℝ] (Spin N → ℝ) where
  toFun p s := p.1 + ⟪p.2,(Q s).val⟫_ℝ
  map_add' p q := by
    ext s
    simp only [Prod.fst_add,Prod.snd_add,inner_add_left,Pi.add_apply]
    ring
  map_smul' c p := by
    ext s
    simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,
      Pi.smul_apply,smul_eq_mul,mul_add]

theorem affineReading_apply (Q : Spin N → Spin M) (p : ℝ × SpinSpace M) (s : Spin N) :
    affineReading Q p s = p.1 + ⟪p.2,(Q s).val⟫_ℝ := rfl

theorem continuous_affineReading (hQ : Continuous Q) (p : ℝ × SpinSpace M) :
    Continuous (affineReading Q p) :=
  continuous_const.add (continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp hQ))

theorem affineReading_mean (hQ : Continuous Q) (ν : ProbabilityMeasure (SpinConfiguration N))
    (p : ℝ × SpinSpace M) :
    (∫ σ, affineReading Q p (σ 0) ∂ν.toMeasure) =
      p.1 + ⟪p.2,magnetization (imageLaw Q ν)⟫_ℝ := by
  rw [magnetization,← integral_inner (integrable_spin (imageLaw Q ν) 0),
    integral_imageLaw Q ν hQ
      (F := fun σ => ⟪p.2,(σ 0).val⟫_ℝ) (continuous_const.inner (𝕜 := ℝ) (continuous_spin M 0))]
  have hi : Continuous (fun σ : SpinConfiguration N => ⟪p.2,(Q (σ 0)).val⟫_ℝ) :=
    continuous_const.inner (𝕜 := ℝ) ((continuous_subtypeVal.comp hQ).comp (continuous_apply 0))
  simp only [affineReading_apply]
  rw [integral_add (integrable_const _)
    (hi.integrable_of_hasCompactSupport (.of_compactSpace _)),integral_const]
  simp [imageConfig]

def scalarSample (ν : ProbabilityMeasure (SpinConfiguration N)) (F : Spin N → ℝ)
    (r : Scale) (f : RealTest) (σ : SpinConfiguration N) : ℝ :=
  ∑' x : Site, r.val ^ (-(5 : ℝ) / 2) *
    (f (samplePoint r x) * (F (σ x) - ∫ τ, F (τ 0) ∂ν.toMeasure))

theorem scalarSample_affineReading (hQ : Continuous Q) (ν : ProbabilityMeasure (SpinConfiguration N))
    (p : ℝ × SpinSpace M) (r : Scale) (f : RealTest) (σ : SpinConfiguration N) :
    scalarSample ν (affineReading Q p) r f σ =
      fluctuation (magnetization (imageLaw Q ν)) r (imageConfig Q σ) (directionTest p.2 f) := by
  rw [← ((isFluctuation _ r).2 (imageConfig Q σ) (directionTest p.2 f)).tsum_eq]
  unfold scalarSample
  apply tsum_congr
  intro x
  rw [affineReading_mean hQ ν p,affineReading_apply,add_sub_add_left_eq_sub,
    directionTest_apply,real_inner_smul_left,inner_sub_right]
  rfl

theorem scalarSample_zero (ν : ProbabilityMeasure (SpinConfiguration N))
    (r : Scale) (f : RealTest) (σ : SpinConfiguration N) :
    scalarSample ν 0 r f σ = 0 := by simp [scalarSample]

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Harmonic
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.Linarith

/-! Far pairs use the response ratio at the wall of cancellation.
Near pairs use smaller walls and retain the resulting first response.
In both cases the microscopic readings can be untruncated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics LayerBridge.Exterior LayerBridge.Surface
open FixedCenter.Large.Cylinder (sq_integral_mul_le)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
local notation "Ω" => SpinConfiguration 2

structure WallBound (β : ℝ) (μ π : ProbabilityMeasure Ω) (A D : Finset Site)
    (b E : ℝ) : Prop where
  outer : Updates β D π
  inner : ResamplesWindow β A μ
  region : A ⊆ D
  invariant : Angle.Invariant β μ A
  wire_le : ∀ x i, |wire β μ D A x i| ≤ b
  small : ∀ x i, |wire β μ D A x i| ≤ 1/4
  bounded : ∀ σ i, |signal β μ D A σ i| ≤ 1
  nonneg : 0 ≤ E
  moment : (∫ σ, error β μ D A (signal β μ D A) σ ^ 2 ∂π.toMeasure) ≤ E^2

variable {β : ℝ} {μ π : ProbabilityMeasure Ω} {A D : Finset Site}
    {F G : Fin 2 → Ω → ℝ} {M N b E : ℝ}

namespace WallBound

variable (h : WallBound β μ π A D b E)
include h

theorem range (σ : Ω) (x : Pattern 2 A) :
    model β μ D A (signal β μ D A σ) x ∈ Set.Icc (0 : ℝ) 2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (model_bound h.small (h.bounded σ) x)
  constructor <;> linarith only [h₁,h₂]

theorem first_sq (hf : VectorTest A F) (j : Fin 2) (hs : Size μ π (F j) M) :
    response β D F ^ 2 ≤ M * b^2 := by
  have he : first β D (F j) j = response β D F :=
    (hf.matrix β D hf.continuous j j).trans (ite_eq_left rfl)
  rw [← he,first_on h.inner h.region (hf.continuous j) (hf.support j)]
  let w (σ : Ω) := wire β μ D A (read A σ) j
  have hw : Continuous w := (continuous_wire _ _ _ _ _).comp (continuous_read A)
  have hh : (∫ σ, w σ ^ 2 ∂μ.toMeasure) ≤ b^2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrable_const (b^2)) (ae_of_all _ fun σ => ?_)).trans_eq (by simp)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.wire_le _ _) 2
  exact (sq_integral_mul_le (hf.continuous j) hw).trans
    (mul_le_mul hs.second hh (integral_nonneg fun _ => sq_nonneg _) hs.nonneg)

theorem far (hf : VectorTest A F) (hg : VectorTest A G) (hp : response β D G ≠ 0)
    (j : Fin 2) (hs : Size μ π (F j) M) (ht : Size μ π (G j) N) :
    (∫ σ, wall β D (residual F G (ratio β D F G) j) σ ^ 2 ∂π.toMeasure) ≤
      6 * E * (4 * (M + ratio β D F G ^ 2 * N)) := by
  have hr := hf.sub hg (ratio β D F G)
  have hz := hs.sub ht (hf.continuous j) (hg.continuous j) (ratio β D F G)
  have he := prediction_error h.outer h.inner h.region (hr.continuous j) (hr.support j)
    (continuous_signal _ _ _ _) h.range hz.nonneg h.nonneg hz.second hz.fourth h.moment
  simpa only [cancel hf hg h.inner h.invariant h.region hp,sub_zero] using he

theorem near (hf : VectorTest A F) (j : Fin 2) (hs : Size μ π (F j) M) :
    (∫ σ, wall β D (F j) σ ^ 2 ∂π.toMeasure) ≤ 12 * E * M + 2 * (M * b^2) := by
  let u := wall β D (F j)
  let v (σ : Ω) := response β D F * signal β μ D A σ j
  have hu : Continuous u := continuous_wall _ _ (hf.continuous _)
  have hv : Continuous v := continuous_const.mul (continuous_signal _ _ _ _ _)
  have he : (∫ σ, (u σ - v σ)^2 ∂π.toMeasure) ≤ 6 * E * M := by
    have hz := prediction_error h.outer h.inner h.region (hf.continuous j) (hf.support j)
      (continuous_signal _ _ _ _) h.range hs.nonneg h.nonneg hs.second hs.fourth h.moment
    simp_rw [hf.toColors.linear h.inner h.invariant D hf.continuous hf.support] at hz
    exact hz
  have hi : Integrable (fun σ => 2 * (u σ - v σ)^2) π.toMeasure :=
    (((hu.sub hv).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hi.add (integrable_const (2 * (M * b^2)))) (ae_of_all _ fun σ => ?_)).trans ?_
  · change u σ ^ 2 ≤ 2 * (u σ - v σ)^2 + 2 * (M * b^2)
    have hh : v σ ^ 2 ≤ M * b^2 := by
      have hv' : |v σ| ≤ |response β D F| := by
        unfold v
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (h.bounded σ j)
      simpa only [sq_abs] using
        (pow_le_pow_left₀ (abs_nonneg _) hv' 2).trans ((sq_abs _).trans_le (h.first_sq hf j hs))
    linarith only [hh,sq_nonneg (u σ - 2*v σ)]
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul]
  linarith only [he]

end WallBound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end

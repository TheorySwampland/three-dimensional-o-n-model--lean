module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone.Sixth

/-! Lattice inequalities for a boundary state with at least two components,
summable/average.md: positivity of the deficit form, its value on one window,
and the comparison of two connected triples with the Gaussian value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric spinSymmetric_of_isotropic)
open Threshold (BoundaryState)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F g h k g' h' k' : Site →₀ ℝ}

/-- One leg in the component `i` and two legs in `j`, without its linear part. -/
def triple (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (g h k : Site →₀ ℝ)
    (σ : SpinConfiguration N) : ℝ :=
  field i g σ * field j h σ * field j k σ - green i ν h k * field i g σ

/-- The covariance of two triples in terms of connected moments. -/
theorem triple_eq (hs : IsSpinSymmetric ν) (hij : i ≠ j) (g h k g' h' k' : Site →₀ ℝ) :
    (∫ σ, triple i j ν g h k σ * triple i j ν g' h' k' σ ∂ν.toMeasure) -
        green i ν g g' * (green i ν h h' * green i ν k k' + green i ν h k' * green i ν k h') =
      six (average ν) (leg i g) (leg i g') (leg j h) (leg j k) (leg j h') (leg j k') -
        green i ν g g' * (cross i j ν h k h' k' + cross i j ν h h' k k' + cross i j ν h k' k h') -
        (green i ν h h' * cross i j ν g g' k k' + green i ν h k' * cross i j ν g g' k h' +
          green i ν k h' * cross i j ν g g' h k' + green i ν k k' * cross i j ν g g' h h') := by
  have he : (∫ σ, triple i j ν g h k σ * triple i j ν g' h' k' σ ∂ν.toMeasure) =
      average ν (leg i g * leg i g' * (leg j h * leg j k * (leg j h' * leg j k'))) -
        green i ν h' k' * average ν (leg i g * leg i g' * (leg j h * leg j k)) -
        green i ν h k * average ν (leg i g * leg i g' * (leg j h' * leg j k')) +
        green i ν h k * green i ν h' k' * average ν (leg i g * leg i g') := by
    simp only [← smul_eq_mul (_ : ℝ) (average ν _)]
    rw [← map_smul,← map_smul,← map_smul,← map_sub,← map_sub,← map_add,average_apply]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [triple,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.mul_apply,
      ContinuousMap.smul_apply,smul_eq_mul,leg_apply]
    ring
  rw [he,six]
  simp only [two_eq hs hij,four_other hs hij,four_same hs hij h k h' k',← green_average,
    cross_average]
  ring

/-- Six points: the covariance of two triples differs from its Gaussian value by at
most the two-point form times the deficit of a dominating window. -/
theorem triple_abs (hs : BoundaryState β ν) (hij : i ≠ j) (hg : Below F g) (hh : Below F h)
    (hk : Below F k) (hg' : Below F g') (hh' : Below F h') (hk' : Below F k') :
    |(∫ σ, triple i j ν g h k σ * triple i j ν g' h' k' σ ∂ν.toMeasure) -
        green i ν g g' * (green i ν h h' * green i ν k k' + green i ν h k' * green i ν k h')| ≤
      (3 * 16^6 + 21) * (green i ν F F * form i j ν F F F F) := by
  have hF := hg.nonneg
  have hG := green_nonneg hs hij hF hF
  have hc {a b c d : Site →₀ ℝ} (ha : Below F a) (hb : Below F b) (hc : Below F c)
      (hd : Below F d) := cross_abs hs hij ha hb hc hd
  have hp {a b : Site →₀ ℝ} {x y : ℝ} (ha : Below F a) (hb : Below F b) (hx : |x| ≤ y) :
      |green i ν a b * x| ≤ green i ν F F * y := by
    rw [abs_mul]
    exact mul_le_mul (green_abs hs hij ha hb) hx (abs_nonneg _) hG
  rw [triple_eq (spinSymmetric_of_isotropic hs.isotropic) hij]
  have a0 := abs_le.mp (six_abs hs hij hg hg' hh hk hh' hk')
  have a1 := abs_le.mp (hp hg hg' (hc hh hk hh' hk'))
  have a2 := abs_le.mp (hp hg hg' (hc hh hh' hk hk'))
  have a3 := abs_le.mp (hp hg hg' (hc hh hk' hk hh'))
  have a4 := abs_le.mp (hp hh hh' (hc hg hg' hk hk'))
  have a5 := abs_le.mp (hp hh hk' (hc hg hg' hk hh'))
  have a6 := abs_le.mp (hp hk hh' (hc hg hg' hh hk'))
  have a7 := abs_le.mp (hp hk hk' (hc hg hg' hh hh'))
  rw [size] at a0
  exact abs_le.mpr
    ⟨by linarith [a0.1,a1.2,a2.2,a3.2,a4.2,a5.2,a6.2,a7.2],
      by linarith [a0.2,a1.1,a2.1,a3.1,a4.1,a5.1,a6.1,a7.1]⟩

/-- Positivity of the deficit for a signed pair and a nonnegative pair. -/
theorem positive (hij : i ≠ j) (hs : BoundaryState β ν) (f : Site →₀ ℝ) (hh : 0 ≤ h)
    (hk : 0 ≤ k) : 0 ≤ form i j ν f f h k := form_nonneg hs hij f hh hk

/-- The deficit of one window. -/
theorem diagonal (hij : i ≠ j) (hs : BoundaryState β ν) (f : Site →₀ ℝ) : form i j ν f f f f =
    green i ν f f ^ 2 - (∫ σ, field i f σ ^ 4 ∂ν.toMeasure) / 3 := form_fourth_moment hs hij f

/-- The comparison of six points with a constant which depends on nothing. -/
theorem sixth : ∃ C : ℝ, ∀ {N : ℕ+} {i j : Fin N} {β : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration N)}, i ≠ j → BoundaryState β ν →
    ∀ F : Site →₀ ℝ, 0 ≤ F → ∀ g h k g' h' k' : Site →₀ ℝ,
      (∀ x, |g x| ≤ F x) → (∀ x, |h x| ≤ F x) → (∀ x, |k x| ≤ F x) →
      (∀ x, |g' x| ≤ F x) → (∀ x, |h' x| ≤ F x) → (∀ x, |k' x| ≤ F x) →
      |(∫ σ, (field i g σ * field j h σ * field j k σ - green i ν h k * field i g σ) *
          (field i g' σ * field j h' σ * field j k' σ - green i ν h' k' * field i g' σ)
            ∂ν.toMeasure) -
        green i ν g g' * (green i ν h h' * green i ν k k' + green i ν h k' * green i ν k h')| ≤
      C * green i ν F F * form i j ν F F F F :=
  ⟨3 * 16^6 + 21,fun hij hs _ _ _ _ _ _ _ _ hg hh hk hg' hh' hk' =>
    (triple_abs hs hij hg hh hk hg' hh' hk').trans_eq (mul_assoc ..).symm⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.MoveHole

/-! Small-set domination on the rim implies uniform tail control for
the unnormalized conditional expectation of a positive reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Threshold (reflected free_at_chi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed (IsBoundedObservable)

variable {A Z : Reading} {D : Set Site} {M : ℝ}

def tilt (Z : Reading) := vacuum.withDensity (fun σ => ENNReal.ofReal (Z σ))

theorem tilted (hm : Measurable Z) (hz : ∀ σ, 0 ≤ Z σ) (A : Reading) :
    (∫ σ, A σ ∂tilt Z) = ∫ σ, Z σ * A σ ∂vacuum := by
  rw [tilt,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hz σ),smul_eq_mul]

private theorem projected_mass (hi : Integrable Z vacuum) (D : Set Site) :
    (∫ σ, Z σ ∂vacuum) = ∫ σ, predictOld D Z σ ∂vacuum := by
  simpa only [mul_one] using projected_integral hi (Y := fun _ => (1:ℝ))
    (A := D) measurable_const (fun _ _ _ => rfl)
    (show Integrable (Z * (fun _ => (1:ℝ))) vacuum from hi.mul_const 1)

theorem large_prediction (D : Set Site) (hm : Measurable Z)
    (hi : Integrable Z vacuum) (hz : ∀ σ, 0 ≤ Z σ) (hM : 0 ≤ M) :
    ∃ A : Reading, Valid A ∧ DependsOn A D ∧
      M * (∫ σ, A σ ∂vacuum) ≤ (∫ σ, Z σ ∂vacuum) ∧
      (∫ σ, (|predictOld D Z σ| - M)⁺ ∂vacuum) ≤ ∫ σ, A σ ∂tilt Z := by
  let P := predictOld D Z
  let A : Reading := fun σ => if M < P σ then 1 else 0
  have hp : Measurable P := hm.stronglyMeasurable.integral_kernel.measurable
  have hp₀ (σ) : 0 ≤ P σ := integral_nonneg hz
  have hv : Valid A := by
    refine ⟨Measurable.ite (measurableSet_lt measurable_const hp)
      measurable_const measurable_const,fun σ => ?_⟩
    unfold A
    split <;> simp
  have hs : DependsOn A D := fun _ _ h =>
    congrArg (fun x => if M < x then (1:ℝ) else 0) (predictOld_on D Z h)
  have hP : Integrable P vacuum := predicted_int hi D
  refine ⟨A,hv,hs,?_,?_⟩
  · rw [← integral_const_mul,projected_mass hi D]
    apply integral_mono ((hv.int vacuum).const_mul M) hP
    intro σ
    change M * A σ ≤ P σ
    by_cases h : M < P σ
    · rw [show A σ = 1 from by unfold A; simp only [h,↓reduceIte],mul_one]
      exact h.le
    rw [show A σ = 0 from by unfold A; simp only [h,↓reduceIte],mul_zero]
    exact hp₀ σ
  rw [tilted hm hz,projected_integral hi hv.1 hs (hi.mul_bdd hv.1.aestronglyMeasurable
    (c := 1) (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hv.abs σ)))]
  have h₁ : Integrable (fun σ => (|P σ| - M)⁺) vacuum :=
    (hP.abs.sub (integrable_const M)).sup (integrable_const (0:ℝ))
  have h₂ := hP.mul_bdd hv.1.aestronglyMeasurable (c := 1)
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hv.abs σ))
  refine integral_mono h₁ h₂ fun σ => ?_
  change (|P σ| - M)⁺ ≤ P σ * A σ
  rw [abs_of_nonneg (hp₀ σ)]
  unfold A
  split
  · rw [mul_one]
    exact sup_le (sub_le_self _ hM) (hp₀ σ)
  · rw [mul_zero]
    exact sup_le (sub_nonpos.mpr (le_of_not_gt ‹_›)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end

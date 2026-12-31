module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondReading

/-! A local Gibbs update can precede the complete quadratic test.
Integrating out one of the two replicas makes the exterior support explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant

open PhaseDiagram Synchronous
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

def predict (β : ℝ) (A : Finset Site) (X : Reading) : Reading :=
  ⟨gibbsAverage β A X, continuous_update_reading β A X⟩

variable {A T : Finset Site} {V X Y : Reading} {β : ℝ}

theorem predict_depends (hX : DependsOn X (T : Set Site)) (hA : neighborhood A ⊆ T) :
    DependsOn (predict β A X) (T : Set Site) := by
  apply (gibbsAverage_dependsOn X.continuous.measurable hX A (β := β)).mono
  exact Finset.coe_subset.mpr (Finset.sdiff_subset.trans (Finset.union_subset
    (Finset.Subset.refl _) hA))

theorem predict_mul (β : ℝ) (X : Reading) (hV : DependsOn V (A : Set Site)ᶜ) :
    E (XY.freeState β) (predict β A X * V) = E (XY.freeState β) (X * V) := by
  apply integral_gibbsAverage_mul (XY.freeState_gibbs β)
    (.of_continuous X.continuous) (.of_continuous V.continuous) (Λ := A)
  exact fun σ η => hV fun _ hx => dite_eq_right hx

theorem second_predict (β : ℝ) (X : Reading) (hY : DependsOn Y (A : Set Site)ᶜ)
    {J : Type} [Fintype J] {q : J → XY.Charge Site} (a : J → ℝ)
    (hq : ∀ j, DependsOn (q j) (A : Set Site)ᶜ) :
    second (XY.freeState β) X Y q a = second (XY.freeState β) (predict β A X) Y q a := by
  rw [second_comm, second_comm _ (predict β A X), second_eq_cov, second_eq_cov,
    cov, cov, contraction_zero, mul_comm (contraction ..), mul_comm (contraction ..),
    predict_mul β X (contraction_depends _ _ _ _ hY hq), zero_mul, zero_mul]

theorem charge_depends {B : Set Site} {x z : Site} (hx : x ∈ B) (hz : z ∈ B) :
    DependsOn (XY.evaluation x / XY.evaluation z) B := by
  intro σ τ h
  change σ x / σ z = τ x / τ z
  rw [h x hx, h z hz]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant
end

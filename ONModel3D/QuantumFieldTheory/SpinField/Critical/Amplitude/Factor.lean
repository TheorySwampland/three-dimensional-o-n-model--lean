module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Sample

/-! At fixed projection the finite spin weight factors into the two
sign weights and a factor constant in the planar directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Charge (Disc discRadius discRadius_nonneg continuous_discRadius spinProj joinSpin)
open Activation (Record pr continuous_pr)
open Sign (Assignment height)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {D Λ : Finset Site} {β : ℝ}

theorem split_inner (h : i ≠ j) (τ : SpinConfiguration N) (x y : Site) :
    ⟪(τ x).val,(τ y).val⟫_ℝ =
      ⟪(pr i j τ x).val,(pr i j τ y).val⟫_ℝ + coordinate i τ x * coordinate i τ y +
      coordinate j τ x * coordinate j τ y := by
  rw [Charge.inner_split h]
  simp [pr,Charge.coord,coordinate,add_assoc]

def fixed (β : ℝ) (Λ : Finset Site) (U : Record i j) : ℝ :=
  Real.exp (β * ∑ e ∈ incidentBonds Λ, ⟪(U e.1).val,(U (target e)).val⟫_ℝ)

theorem weight_split (h : i ≠ j) (β : ℝ) (Λ : Finset Site) (τ : SpinConfiguration N)
    (η : Pattern N Λ) :
    weight β Λ (fun x => (τ x).val) η = fixed β Λ (pr i j (fillRegion Λ τ η)) *
      (Real.exp (β * energy (incidentBonds Λ) (coordinate i (fillRegion Λ τ η))) *
       Real.exp (β * energy (incidentBonds Λ) (coordinate j (fillRegion Λ τ η)))) := by
  rw [weight_fill,fixed,← Real.exp_add,← Real.exp_add,← mul_add,← mul_add,energy,energy,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine congrArg (fun z => Real.exp (β*z)) (Finset.sum_congr rfl fun e _ => ?_)
  rw [← add_assoc]
  exact split_inner h _ _ _


variable (h : i ≠ j) (τ : SpinConfiguration N) (U : ↥Λ → Disc i j)
  (t : ↥Λ → I) (b c : Assignment Λ)

theorem weight_pattern (β : ℝ) :
    weight β Λ (fun x => (τ x).val) (pattern h U t b c) =
      fixed β Λ (extend τ U) *
      (w β (profile (length (extend τ U)) (coordinate i τ) t) b *
       w β (profile (length (extend τ U)) (coordinate j τ) (otherBlock t)) c) := by
  rw [weight_split h,show fillRegion Λ τ (pattern h U t b c) = sample h τ U t b c from rfl,
    pr_sample,first_sample,second_sample]
  rfl

theorem sum_pattern (β : ℝ) :
    (∑ b, ∑ c, weight β Λ (fun x => (τ x).val) (pattern h U t b c)) =
      fixed β Λ (extend τ U) *
        density β Λ (length (extend τ U)) (coordinate i τ) (coordinate j τ) t := by
  simp only [weight_pattern,← Finset.mul_sum]
  rw [density,mass,mass,Finset.sum_mul]

def updateSample (h : i ≠ j) (τ : SpinConfiguration N)
    (U : ↥Λ → Disc i j) (z : ↥Λ → Circle) :=
  fillRegion Λ τ (Charge.joined (↥Λ) h (U,z))

theorem continuous_updateSample :
    Continuous (updateSample h τ U) :=
  (continuous_fill Λ τ).comp ((Charge.continuous_joined (↥Λ) h).comp
    (continuous_const.prodMk continuous_id))

theorem integral_fixed (β : ℝ) {F : SpinConfiguration N → ℝ} (hf : Continuous F)
    {G : (↥Λ → I) → ℝ} (he : ∀ t b c, F (sample h τ U t b c) = G t) :
    signCount (↥Λ) * (∫ z, F (updateSample h τ U z) *
      weight β Λ (fun x => (τ x).val) (Charge.joined (↥Λ) h (U,z)) ∂XY.product (↥Λ)) =
    fixed β Λ (extend τ U) * ∫ t, G t *
      density β Λ (length (extend τ U)) (coordinate i τ) (coordinate j τ) t ∂prior Λ := by
  have hj := (Charge.continuous_joined (↥Λ) h).comp (continuous_const (y := U) |>.prodMk
    (continuous_id (X := (↥Λ → Circle))))
  have hw := (continuous_weight β Λ (fun x => (τ x).val)).comp hj
  rw [integral_direction (F := fun z => F (updateSample h τ U z) *
      weight β Λ (fun x => (τ x).val) (Charge.joined (↥Λ) h (U,z)))
      ((hf.comp (continuous_updateSample h τ U)).mul hw),
    ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  change (∑ b, ∑ c, F (sample h τ U v b c) *
    weight β Λ (fun x => (τ x).val) (pattern h U v b c)) = _
  simp only [he,← Finset.mul_sum,sum_pattern]
  rw [mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Update

/-! The finite conditional direction update. The projection inside
the region is prescribed and the exterior spins are unchanged. -/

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

variable {F G : SpinConfiguration N → ℝ}

def inside (D : Finset Site) (U : Record i j) (x : ↥D) : Disc i j := U x.val

def circleZ (h : i ≠ j) (β : ℝ) (τ : SpinConfiguration N) (W : ↥D → Disc i j) : ℝ :=
  ∫ z, weight β D (fun x => (τ x).val) (Charge.joined (↥D) h (W,z)) ∂XY.product (↥D)

def regenerate (h : i ≠ j) (β : ℝ) (D : Finset Site) (U : Record i j)
    (τ : SpinConfiguration N) (F : SpinConfiguration N → ℝ) : ℝ :=
  circleIntegral h β τ (inside D U) F / circleZ h β τ (inside D U)

theorem continuous_inside (i j : Fin N) (D : Finset Site) :
    Continuous (inside (i := i) (j := j) D) :=
  continuous_pi fun x => continuous_apply x.val

theorem continuous_circleWeight (h : i ≠ j) (β : ℝ) (τ : SpinConfiguration N)
    (W : ↥D → Disc i j) :
    Continuous fun z => weight β D (fun x => (τ x).val) (Charge.joined (↥D) h (W,z)) :=
  (continuous_weight _ _ _).comp ((Charge.continuous_joined (↥D) h).comp
    (continuous_const.prodMk continuous_id))

theorem circleZ_pos (h : i ≠ j) (β : ℝ) (τ : SpinConfiguration N)
    (W : ↥D → Disc i j) : 0 < circleZ h β τ W := by
  let f := fun z => weight β D (fun x => (τ x).val) (Charge.joined (↥D) h (W,z))
  have hf (z) : 0 < f z := Real.exp_pos _
  change 0 < ∫ z, f z ∂XY.product (↥D)
  rw [integral_pos_iff_support_of_nonneg (fun z => (hf z).le)
      ((continuous_circleWeight h β τ W).integrable_of_hasCompactSupport (.of_compactSpace _)),
    show Function.support f = Set.univ from Set.eq_univ_of_forall fun z => (hf z).ne',measure_univ]
  exact zero_lt_one

theorem regenerate_mono (h : i ≠ j) (β : ℝ) (D : Finset Site) (U : Record i j)
    (τ : SpinConfiguration N) (hf : Continuous F) (hg : Continuous G)
    (hle : ∀ z, F (updateSample h τ (inside D U) z) ≤ G (updateSample h τ (inside D U) z)) :
    regenerate h β D U τ F ≤ regenerate h β D U τ G := by
  have hc := continuous_updateSample h τ (inside D U)
  have hw := continuous_circleWeight h β τ (inside D U)
  apply div_le_div_of_nonneg_right _ (circleZ_pos h β τ (inside D U)).le
  exact integral_mono (((hf.comp hc).mul hw).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hg.comp hc).mul hw).integrable_of_hasCompactSupport (.of_compactSpace _)) fun z =>
      mul_le_mul_of_nonneg_right (hle z) (Real.exp_pos _).le

theorem regenerate_const (h : i ≠ j) (β : ℝ) (D : Finset Site) (U : Record i j)
    (τ : SpinConfiguration N) (c : ℝ) : regenerate h β D U τ (fun _ => c) = c := by
  rw [regenerate,circleIntegral,integral_const_mul]
  exact mul_div_cancel_right₀ c (circleZ_pos h β τ (inside D U)).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end

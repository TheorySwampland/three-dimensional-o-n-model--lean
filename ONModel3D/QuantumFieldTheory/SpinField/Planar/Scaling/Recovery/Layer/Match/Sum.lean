module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Shell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Mean-square error of a block sum. The near envelope and the
common far estimate are summed before taking any large scale limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics
open Scaling.Equator.Window.Prediction (gap)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
local notation "Ω" => SpinConfiguration 2

def blend (S : Finset Site) (w : Site → ℝ) (F : Site → Ω → ℝ) (σ : Ω) :=
  ∑ i ∈ S, w i * F i σ

variable {S : Finset Site} {w : Site → ℝ} {F : Site → Ω → ℝ} {W a b : ℝ}
    {π : ProbabilityMeasure Ω} {d m : ℕ}

theorem blend_square (π : ProbabilityMeasure Ω) (w : Site → ℝ)
    (hf : ∀ i ∈ S, Continuous (F i)) :
    (∫ σ, blend S w F σ ^ 2 ∂π.toMeasure) =
      ∑ i ∈ S, ∑ j ∈ S, w i * w j * ∫ σ, F i σ * F j σ ∂π.toMeasure := by
  have hi (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      Integrable (fun σ => w i * F i σ * (w j * F j σ)) π.toMeasure :=
    ((continuous_const.mul (hf i hi)).mul
      (continuous_const.mul (hf j hj))).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [blend,sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i hi' => integrable_finsetSum _ (hi i hi'))]
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [integral_finsetSum _ (hi i hi')]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun σ => by dsimp only; ring)

theorem blend_le (hw : ∀ i ∈ S, |w i| ≤ W) (hf : ∀ i ∈ S, Continuous (F i))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : ∀ i ∈ S, ∀ j ∈ S, gap i j ≤ d →
      |∫ σ, F i σ * F j σ ∂π.toMeasure| ≤ a / (1+(gap i j:ℝ))^2)
    (hd : ∀ i ∈ S, ∀ j ∈ S, d < gap i j →
      |∫ σ, F i σ * F j σ ∂π.toMeasure| ≤ b) :
    (∫ σ, blend S w F σ ^ 2 ∂π.toMeasure) ≤
      S.card * (W ^ 2 * (26 * (1+(d:ℝ)) * a + S.card * b)) := by
  rw [blend_square π w hf,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (radial_sum S i d ha (hn i hi) (hd i hi) hb)
    (sq_nonneg W))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hw i hi) (hw j hj)
    (abs_nonneg _) ((abs_nonneg _).trans (hw i hi))) (abs_nonneg _)

/-- The squared normalization aₛ²/aᵣ² is included in the pair
estimates. With a quadratic near envelope the normalized cost is
linear in the fraction of layers used for the near regime. -/
theorem normalized (hw : ∀ i ∈ box m, |w i| ≤ W / (2*(m:ℝ)+1)^3)
    (hf : ∀ i ∈ box m, Continuous (F i)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : ∀ i ∈ box m, ∀ j ∈ box m, gap i j ≤ d →
      |∫ σ, F i σ * F j σ ∂π.toMeasure| ≤ a * (2*(m:ℝ)+1)^2 / (1+(gap i j:ℝ))^2)
    (hd : ∀ i ∈ box m, ∀ j ∈ box m, d < gap i j →
      |∫ σ, F i σ * F j σ ∂π.toMeasure| ≤ b) :
    (∫ σ, blend (box m) w F σ ^ 2 ∂π.toMeasure) ≤
      W ^ 2 * (26 * a * ((1+(d:ℝ)) / (2*(m:ℝ)+1)) + b) := by
  refine (blend_le hw hf (mul_nonneg ha (sq_nonneg _)) hb hn hd).trans_eq ?_
  rw [box_card]
  push_cast
  have hp : 0 < 2*(m:ℝ)+1 := by positivity
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end

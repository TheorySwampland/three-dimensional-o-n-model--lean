module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Product
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! A single coordinate is retained except on a uniform Gaussian tail.
The cutoff mass is positive at every strictly positive threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

open Finset
variable {ι : Type} {m : ℕ} {Δ b K L A : ℝ}

theorem maximum_zero (m : ℕ) (i : ι) : maximum (0 : Sample m ι) i = 0 := by
  simp [maximum,X]

theorem χ_zero (m : ℕ) (i : ι) (hK : 0 < K) : χ K (0 : Sample m ι) i = 1 :=
  χ_eq_one hK (by rw [maximum_zero]; positivity)

theorem κ_le_one (m : ℕ) (Δ K : ℝ) : κ m Δ K ≤ 1 := by
  refine (integral_mono (integrable_χ m Δ K ()) (integrable_const (1:ℝ))
    (fun W => χ_le_one _ _ _)).trans_eq (by simp)

theorem κ_pos (m : ℕ) (hΔ : 0 < Δ) (hK : 0 < K) : 0 < κ m Δ K := by
  have : (gaussianReal 0 Δ.toNNReal).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' _ (Real.toNNReal_pos.mpr hΔ).ne').isOpenPosMeasure
  have : (step Unit Δ).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (fun _ : Unit => gaussianReal 0 Δ.toNNReal)
  have : (law m Unit Δ).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (fun _ : Fin m => step Unit Δ)
  exact (integral_pos_iff_support_of_nonneg (fun W => χ_nonneg K W ())
    (integrable_χ m Δ K ())).mpr ((continuous_χ K ()).isOpen_support.measure_pos _
      ⟨0,(χ_zero m () hK).trans_ne one_ne_zero⟩)

theorem κ_lower (m : ℕ) (hΔ : 0 < Δ) (hb : 0 < b) (hm : (m:ℝ)*Δ ≤ b) (hK : 0 < K) :
    1-2*Real.exp (-(K^2/(8*b))) ≤ κ m Δ K := by
  let U : Set (Column m) := {w | K/2 ≤ maximum w ()}
  have hU : MeasurableSet U := measurableSet_le measurable_const (continuous_maximum ()).measurable
  have hi : Integrable (U.indicator (fun _ => (1:ℝ))) (law m Unit Δ) :=
    (integrable_const _).indicator hU
  have hu (w : Column m) : 1-χ K w () ≤ U.indicator (fun _ => (1:ℝ)) w := by
    by_cases he : w ∈ U
    · rw [Set.indicator_of_mem he]
      exact sub_le_self _ (χ_nonneg _ _ _)
    rw [Set.indicator_of_notMem he,χ_eq_one hK (le_of_not_ge he),sub_self]
  have hx := integral_mono ((integrable_const (1:ℝ)).sub (integrable_χ m Δ K ())) hi hu
  erw [integral_sub (integrable_const _) (integrable_χ m Δ K ()), integral_indicator_one hU,
    integral_const,probReal_univ,one_smul] at hx
  have he := hx.trans (maximum_le m () hΔ hb hm (by positivity : 0 < K/2))
  rw [show (K/2)^2/(2*b) = K^2/(8*b) by ring] at he
  unfold κ
  linarith only [he]

theorem half_le_κ (m : ℕ) (hΔ : 0 < Δ) (hb : 0 < b) (hm : (m:ℝ)*Δ ≤ b) (hK : 0 < K)
    (h : 2*Real.exp (-(K^2/(8*b))) ≤ 1/2) : 1/2 ≤ κ m Δ K :=
  (by linarith only [h] : 1/2 ≤ 1-2*Real.exp (-(K^2/(8*b)))).trans (κ_lower m hΔ hb hm hK)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end

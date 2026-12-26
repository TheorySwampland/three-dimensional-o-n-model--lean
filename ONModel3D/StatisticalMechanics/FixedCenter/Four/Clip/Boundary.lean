module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Tail
import Mathlib.Tactic

/-! The cutoff varies only on a Gaussian tail. An upper bound at the initial
position of each shift suffices for the integration by parts formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

open Finset
variable {ι : Type} {m : ℕ} {Δ b K L A : ℝ}

theorem F_nonneg (hK : 0 < K) (W : Sample m ι) (i : ι) : 0 ≤ F K W i := by
  unfold F
  split <;> positivity

theorem F_eq (K : ℝ) (i : ι) : (fun W : Sample m ι => F K W i) =
    {W : Sample m ι | K/4 ≤ maximum W i}.indicator (fun _ => 2/K) := by
  ext W
  simp only [F,Set.indicator,Set.mem_ofPred_eq]

theorem measurable_F [Fintype ι] (K : ℝ) (i : ι) : Measurable (fun W : Sample m ι => F K W i) := by
  rw [F_eq]
  exact measurable_const.indicator (measurableSet_le measurable_const (continuous_maximum i).measurable)

theorem integrable_F [Fintype ι] (m : ℕ) (Δ K : ℝ) (i : ι) :
    Integrable (fun W => F K W i) (law m ι Δ) := by
  rw [F_eq]
  exact (integrable_const _).indicator (measurableSet_le measurable_const
    (continuous_maximum i).measurable)

theorem integral_F [Fintype ι] [DecidableEq ι] (m : ℕ) (i : ι) (hΔ : 0 < Δ)
    (hb : 0 < b) (hm : (m:ℝ)*Δ ≤ b) (hK : 0 < K) :
    (∫ W, F K W i ∂law m ι Δ) ≤ 4 * Real.exp (-(K^2/(32*b))) / K := by
  rw [F_eq,integral_indicator (measurableSet_le measurable_const
    (continuous_maximum i).measurable), setIntegral_const,smul_eq_mul]
  have ht := maximum_le m i hΔ hb hm (by positivity : 0 < K/4)
  rw [show (K/4)^2/(2*b) = K^2/(32*b) by ring] at ht
  exact (mul_le_mul_of_nonneg_right ht (show 0 ≤ 2/K by positivity)).trans_eq (by ring)

private theorem cutoff_le {x y r : ℝ} (hK : 0 < K) (hr : 0 ≤ r) (h : x-y ≤ r) :
    min 1 (max 0 (2-2*y/K)) ≤ min 1 (max 0 (2-2*x/K)) + r*(2/K) := by
  have h₀ : 0 ≤ r*(2/K) := by positivity
  rcases le_total 1 (max 0 (2-2*x/K)) with hu | hu
  · rw [min_eq_left hu]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right h₀)
  rw [min_eq_right hu]
  refine (min_le_right _ _).trans (max_le (add_nonneg (le_max_left _ _) h₀) ?_)
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  field_simp
  linarith

variable [DecidableEq ι]
open Innovation (Control)

theorem χ_shift (hK : 0 < K) (rev : Bool) (j : Fin m) (i : ι) (r : ℝ) (W : Sample m ι) :
    χ K (Innovation.shift rev j i r W) i ≤ χ K W i + |r| * F K W i := by
  unfold F
  split
  · refine cutoff_le hK (abs_nonneg _) ?_
    exact (le_abs_self _).trans (by
      rw [abs_sub_comm]
      exact Innovation.abs_maximum_shift rev j i r W i)
  · next h =>
    rw [χ_eq_one hK ((not_le.mp h).le.trans (by linarith only [hK])), mul_zero, add_zero]
    exact χ_le_one _ _ _

theorem control (hK : 0 < K) {B : ℝ} (hB : 0 ≤ B)
    {rev : Bool} {j : Fin m} {i : ι} {G : Sample m ι → ℝ}
    (hg : ∀ W, maximum W i < K → 0 ≤ G W ∧ G W ≤ B)
    (hs : ∀ᶠ r : ℝ in 𝓝 0, ∀ W, maximum W i < K → maximum (Innovation.shift rev j i r W) i < K →
      G (Innovation.shift rev j i r W) ≤ Real.exp (L*|r|) * G W) :
    Control rev j i L (fun W => χ K W i * G W) (fun W => B * F K W i) := by
  refine Control.of_cutoff (fun W => χ_nonneg K W i) hB (fun W => F_nonneg hK W i)
    (fun W h => hg W ((χ_pos_iff hK W i).mp h))
    (Eventually.of_forall fun r W => χ_shift hK rev j i r W) ?_
  filter_upwards [hs] with r hr W h₁ h₂
  exact hr W ((χ_pos_iff hK _ _).mp h₁) ((χ_pos_iff hK _ _).mp h₂)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end

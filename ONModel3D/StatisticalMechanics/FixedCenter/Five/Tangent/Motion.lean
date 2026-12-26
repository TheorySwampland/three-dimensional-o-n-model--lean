module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Chart
import Mathlib.Tactic

/-! Forward and short reverse changes of variables. The trace terms
cancel pointwise under the same linear combination as the density slopes. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open MeasureTheory Set Linear Real
open scoped NNReal

variable {ℓ : ℝ}

theorem cancel_linear (hℓ : 0 < ℓ) {l e f g v : ℝ}
    (hf : l - e + v ≤ f) (hg : -ℓ * l - (-ℓ) ^ 2 * e ≤ g) :
    v - (1 + ℓ) * e ≤ f + ℓ⁻¹ * g := by
  have h := mul_le_mul_of_nonneg_left hg (inv_pos.mpr hℓ).le
  have he : ℓ⁻¹ * (-ℓ * l - (-ℓ) ^ 2 * e) = -l - ℓ * e := by field_simp
  rw [he] at h
  linarith only [hf, h]

variable {V κ : Type} [Fintype V] [Fintype κ] [DecidableEq V]
    {L : Matrix κ κ ℝ} {q C s r : ℝ} {g : (V → ℝ) → V → ℝ}

def jacobianError (g : (V → ℝ) → V → ℝ) (z : κ × V → ℝ) : ℝ :=
  ∑ c, hsSq (jacobian g (replica z c))

theorem jacobianError_nonneg (g : (V → ℝ) → V → ℝ) (z : κ × V → ℝ) :
    0 ≤ jacobianError g z := Finset.sum_nonneg fun _ _ => hsSq_nonneg _

variable [DecidableEq κ]

theorem motion_experiment (hL : Dissipative L q) (hg : FieldBound g s C) (hC : 3 + C ≤ q)
    (hs : s ∈ Ioo 0 1) (hr : Step s r) (hLip : ∃ K, LipschitzWith K g) :
    Change.Motion (experiment L s g r) := by
  obtain ⟨K, hK⟩ := hLip
  refine ⟨(lipschitzWith_experiment L s r hK).continuous.measurable,
    hL.injective_experiment hg hC hs hr, ?_⟩
  filter_upwards [hL.ae_log_det_experiment hg hC hs hr hK] with z hz
  exact ⟨hz.1, hz.2.1.ne'⟩

theorem log_det_cancel (hL : Dissipative L q) (hg : FieldBound g s C) (hC : 3 + C ≤ q)
    (hs : s ∈ Ioo 0 1) (hℓ : 0 < ℓ) (hr : ℓ ≤ s * (1 - s))
    {z : κ × V → ℝ} (hz : ∀ c, DifferentiableAt ℝ g (replica z c)) :
    -(1 + ℓ) * jacobianError g z ≤
      log |(fderiv ℝ (experiment L s g 1) z).det| +
        ℓ⁻¹ * log |(fderiv ℝ (experiment L s g (-ℓ)) z).det| := by
  obtain ⟨hp, hf⟩ := hL.log_det_experiment hg hC hs (step_forward s) hz
  obtain ⟨hn, hb⟩ := hL.log_det_experiment hg hC hs (step_reverse hℓ.le hr) hz
  rw [abs_of_pos hp, abs_of_pos hn, neg_mul, ← zero_sub]
  apply cancel_linear hℓ (l := Matrix.trace
    (broadcast V L * (orientation s • block (fun c => jacobian g (replica z c)))))
  · rw [one_mul, one_pow, one_mul] at hf
    unfold jacobianError
    linarith only [(abs_le.mp hf).1]
  · unfold jacobianError
    linarith only [(abs_le.mp hb).1]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

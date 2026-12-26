module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation.Change
import Mathlib.Tactic

/-! The two small translations themselves yield the weighted first moment of
the innovation. No global bound on the path is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology NNReal

variable {ι : Type} [Fintype ι] {m : ℕ} {Δ r L : ℝ}
  {v : Sample m ι} {D F : Sample m ι → ℝ}

theorem small_pair {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝 0, P r) :
    ∀ᶠ r in 𝓝[>] 0, 0 < r ∧ P r ∧ P (-r) := by
  have hn : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝 0) :=
    (by simpa using ((continuous_id.tendsto (0:ℝ)).neg.mono_left nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds h,
    hn.eventually h] with r hr hp hm
  exact ⟨hr,hp,hm⟩

private theorem paired_bound (v W : Sample m ι) (hΔ : 0 < Δ) (hr : 0 < r) :
    |pairing v W| ≤ (Δ/r) * (Real.exp (exponent Δ v r W) + Real.exp (exponent Δ v (-r) W) +
      r^2 / (2*Δ) * pairing v v) := by
  have h₁ := Real.add_one_le_exp (exponent Δ v r W)
  have h₂ := Real.add_one_le_exp (exponent Δ v (-r) W)
  have h₃ := (Real.exp_pos (exponent Δ v r W)).le
  have h₄ := (Real.exp_pos (exponent Δ v (-r) W)).le
  have hx : |r/Δ * pairing v W| ≤
      Real.exp (exponent Δ v r W) + Real.exp (exponent Δ v (-r) W) +
        r^2 / (2*Δ) * pairing v v := by
    simp only [exponent,neg_sq,neg_div] at *
    exact abs_le.mpr ⟨by linarith only [h₂,h₃],by linarith only [h₁,h₄]⟩
  rw [abs_mul, abs_of_pos (div_pos hr hΔ)] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ Δ/r))
  exact le_of_eq (by field_simp)

theorem ShiftBound.integrable_pairing (h : ShiftBound v L D F)
    (hΔ : 0 < Δ) (hd : Measurable D) (h₀ : ∀ W, 0 ≤ D W)
    (hD : Integrable D (law m ι Δ)) (hF : Integrable F (law m ι Δ)) :
    Integrable (fun W => pairing v W * D W) (law m ι Δ) := by
  obtain ⟨r,hr,h₁,h₂⟩ := (small_pair (h.exponential hΔ hd h₀ hD hF)).exists
  have hi := ((h₁.1.add h₂.1).add (hD.const_mul (r^2 / (2*Δ) * pairing v v))).const_mul (Δ/r)
  refine hi.mono' (((continuous_pairing v).measurable.mul hd).aestronglyMeasurable)
    (ae_of_all _ fun W => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h₀ _)]
  exact (mul_le_mul_of_nonneg_right (paired_bound v W hΔ hr) (h₀ W)).trans_eq
    (by simp only [Pi.add_apply]; ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation
end

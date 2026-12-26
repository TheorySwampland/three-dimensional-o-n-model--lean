module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation.Slope
import Mathlib.Tactic

/-! Signed tests invariant under the shift. Separating the two signs gives
exactly one copy of the absolute value in each error term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology NNReal

variable {ι : Type} [Fintype ι] {m : ℕ} {Δ r L : ℝ}
  {v : Sample m ι} {D F : Sample m ι → ℝ}

variable {H : Sample m ι → ℝ}

omit [Fintype ι] in
theorem ShiftBound.mul_left (h : ShiftBound v L D F) (h₀ : ∀ W, 0 ≤ H W)
    (he : ∀ W (r : ℝ), H (W+r • v) = H W) :
    ShiftBound v L (fun W => H W * D W) (fun W => H W * F W) := by
  filter_upwards [h] with r hr W
  rw [he]
  exact (mul_le_mul_of_nonneg_left (hr W) (h₀ W)).trans_eq (by ring)

theorem ShiftBound.signed (h : ShiftBound v L D F) (hΔ : 0 < Δ)
    (hd : Measurable D) (h₀ : ∀ W, 0 ≤ D W) (hH : Measurable H)
    (he : ∀ W (r : ℝ), H (W+r • v) = H W)
    (hD : Integrable (fun W => |H W| * D W) (law m ι Δ))
    (hF : Integrable (fun W => |H W| * F W) (law m ι Δ)) :
    Integrable (fun W => H W * D W * pairing v W) (law m ι Δ) ∧
    |∫ W, H W * D W * pairing v W ∂law m ι Δ| ≤ Δ * (
      L * (∫ W, |H W| * D W ∂law m ι Δ) + ∫ W, |H W| * F W ∂law m ι Δ) := by
  let P (W) := max (H W) 0
  let N (W) := max (-H W) 0
  have hp : Measurable P := hH.max measurable_const
  have hn : Measurable N := hH.neg.max measurable_const
  have hp₀ (W) : 0 ≤ P W := le_max_right _ _
  have hn₀ (W) : 0 ≤ N W := le_max_right _ _
  have ha (W) : P W + N W = |H W| := by
    unfold P N
    rcases le_total 0 (H W) with hW | hW
    · rw [abs_of_nonneg hW,max_eq_left hW,max_eq_right (neg_nonpos.mpr hW),add_zero]
    rw [abs_of_nonpos hW,max_eq_right hW,max_eq_left (neg_nonneg.mpr hW),zero_add]
  have hs (W) : P W - N W = H W := by
    unfold P N
    rcases le_total 0 (H W) with hW | hW
    · rw [max_eq_left hW,max_eq_right (neg_nonpos.mpr hW),sub_zero]
    rw [max_eq_right hW,max_eq_left (neg_nonneg.mpr hW),zero_sub,neg_neg]
  have hp' {G : Sample m ι → ℝ} (hg : Integrable (fun W => |H W| * G W) (law m ι Δ)) :
      Integrable (fun W => P W * G W) (law m ι Δ) := by
    refine (hg.indicator (measurableSet_le (measurable_const (a := (0:ℝ))) hH)).congr (ae_of_all _ fun W => ?_)
    by_cases hW : 0 ≤ H W
    · simp [Set.indicator,P,hW,abs_of_nonneg hW]
    simp [Set.indicator,P,hW,max_eq_right (le_of_not_ge hW)]
  have hn' {G : Sample m ι → ℝ} (hg : Integrable (fun W => |H W| * G W) (law m ι Δ)) :
      Integrable (fun W => N W * G W) (law m ι Δ) := by
    refine (hg.indicator (measurableSet_le hH (measurable_const (a := (0:ℝ))))).congr (ae_of_all _ fun W => ?_)
    by_cases hW : H W ≤ 0
    · simp [Set.indicator,N,hW,abs_of_nonpos hW]
    simp [Set.indicator,N,hW,max_eq_right (neg_nonpos.mpr (le_of_not_ge hW))]
  have hu := h.mul_left hp₀ (fun W r => by unfold P; rw [he])
  have hv := h.mul_left hn₀ (fun W r => by unfold N; rw [he])
  have huu := hu.integrable_pairing hΔ (hp.mul hd) (fun W => mul_nonneg (hp₀ W) (h₀ W))
    (hp' hD) (hp' hF)
  have hvv := hv.integrable_pairing hΔ (hn.mul hd) (fun W => mul_nonneg (hn₀ W) (h₀ W))
    (hn' hD) (hn' hF)
  have hu' := hu.integral_pairing hΔ (hp.mul hd) (fun W => mul_nonneg (hp₀ W) (h₀ W))
    (hp' hD) (hp' hF)
  have hv' := hv.integral_pairing hΔ (hn.mul hd) (fun W => mul_nonneg (hn₀ W) (h₀ W))
    (hn' hD) (hn' hF)
  have hx (W) : H W * D W * pairing v W =
      pairing v W * (P W * D W) - pairing v W * (N W * D W) := by
    rw [← hs W]
    ring
  have hy (G : Sample m ι → ℝ) (W) :
      |H W| * G W = P W * G W + N W * G W := by rw [← ha,add_mul]
  simp only [hx,hy]
  refine ⟨huu.sub hvv,?_⟩
  rw [integral_sub huu hvv,integral_add (hp' hD) (hn' hD),integral_add (hp' hF) (hn' hF)]
  exact (abs_sub _ _).trans ((add_le_add hu' hv').trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation
end

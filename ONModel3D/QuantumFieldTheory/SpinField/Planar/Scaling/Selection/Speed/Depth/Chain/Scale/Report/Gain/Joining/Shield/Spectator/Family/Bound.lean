module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Lift
import Mathlib.Tactic.Positivity

/-! One geometric Taylor coefficient bound works simultaneously on the full unit ball of directions. The fixed shift only changes its prefactor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter
open scoped Classical Topology NNReal ENNReal

variable {V B E F G : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {δ : V → B} {f : V → ℝ → E} {g : V → ℝ → F}

theorem Across.bound (h : Across δ f) (hd : ∀ i, ‖δ i‖ ≤ 1) :
    ∃ K ≥ (1:ℝ), ∀ i, ∀ p : FormalMultilinearSeries ℝ ℝ E,
      HasFPowerSeriesAt (f i) p 0 → ∀ k, ‖p.coeff k‖ ≤ K^(k+1) := by
  obtain ⟨m,a,⟨q,R,hq⟩,he⟩ := h.lift
  obtain ⟨s,hs,hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq.r_pos
  have hs₀ : 0 < (s : ℝ) := ENNReal.coe_pos.mp hs
  obtain ⟨C,hC,hb⟩ := q.norm_mul_pow_le_of_lt_radius (hs'.trans_le hq.r_le)
  let D := C * (s:ℝ)⁻¹ ^ m
  let K := max 1 (max D (s:ℝ)⁻¹)
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K,hK,fun i p hp k => ?_⟩
  rw [line_coeff hq.hasFPowerSeriesAt (δ i) m (he i) hp]
  have hu : ‖((1:ℝ),δ i)‖ ≤ 1 := by
    rw [Prod.norm_def,norm_one]
    exact max_le le_rfl (hd i)
  refine ((q (k+m)).le_opNorm (fun _ => ((1:ℝ),δ i))).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun _ _ => hu))).trans ?_
  have hr := (le_div_iff₀ (pow_pos hs₀ (k+m))).mpr (hb (k+m))
  refine hr.trans ?_
  rw [div_eq_mul_inv,← inv_pow,add_comm k m,pow_add,← mul_assoc,pow_succ']
  exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
    (pow_le_pow_left₀ (inv_pos.mpr hs₀).le
      ((le_max_right _ _).trans (le_max_right _ _)) _) (by positivity) (zero_le_one.trans hK)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end

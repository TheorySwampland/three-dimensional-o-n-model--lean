module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Profile
import Mathlib.Tactic

/-! The cutoff along the axis of a thin tube and the Newton potential of the outer point,
with their derivatives, plateau/tube.md, (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Trial

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Chain (source)
open scoped InnerProductSpace Topology

variable {S : ℝ → ℝ} {κ η a b d : ℝ} {x y : Space}

/-- The cutoff along the axis between `a` and `b`. -/
def along (S : ℝ → ℝ) (η a b : ℝ) (x : Space) : ℝ := S ((x 2 - a) / η) * S ((b - x 2) / η)

theorem contDiff_along (h : IsStep S κ) : ContDiff ℝ 2 (along S η a b) :=
  (h.smooth.comp (((proj 2).contDiff.sub contDiff_const).div_const η)).mul
    (h.smooth.comp ((contDiff_const.sub (proj 2).contDiff).div_const η))

theorem hasFDerivAt_along (h : IsStep S κ) (x : Space) : HasFDerivAt (along S η a b)
    (S ((x 2 - a) / η) • (deriv S ((b - x 2) / η) • (-η⁻¹ • proj 2)) +
      S ((b - x 2) / η) • (deriv S ((x 2 - a) / η) • (η⁻¹ • proj 2))) x := by
  have h1 : HasFDerivAt (fun x : Space => (x 2 - a) / η) (η⁻¹ • proj 2) x := by
    have := ((proj 2).hasFDerivAt (x := x)).sub_const a |>.const_mul η⁻¹
    exact this.congr_of_eventuallyEq (.of_forall fun x => by
      dsimp only [proj]
      rw [div_eq_inv_mul]
      rfl)
  have h2 : HasFDerivAt (fun x : Space => (b - x 2) / η) (-η⁻¹ • proj 2) x := by
    have := ((proj 2).hasFDerivAt (x := x)).const_sub b |>.const_mul η⁻¹
    refine (this.congr_of_eventuallyEq (.of_forall fun x => by
      dsimp only [proj]
      rw [div_eq_inv_mul]
      rfl)).congr_fderiv ?_
    ext v
    simp
  exact ((h.hasDerivAt _).comp_hasFDerivAt x h1).mul ((h.hasDerivAt _).comp_hasFDerivAt x h2)

theorem along_range (h : IsStep S κ) (x : Space) : 0 ≤ along S η a b x ∧ along S η a b x ≤ 1 :=
  ⟨mul_nonneg (h.range _).1 (h.range _).1,
    (mul_le_of_le_one_right (h.range _).1 (h.range _).2).trans (h.range _).2⟩

theorem norm_along_le (h : IsStep S κ) (hκ : κ ≤ 1) (hη : 0 < η) (x : Space) :
    ‖fderiv ℝ (along S η a b) x‖ ≤ 4 / η := by
  rw [(hasFDerivAt_along h x).fderiv]
  have h1 (s t : ℝ) (L : Space →L[ℝ] ℝ) (hL : ‖L‖ ≤ η⁻¹) : ‖S s • (deriv S t • L)‖ ≤ 2 * η⁻¹ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h.range s).1]
    have h2 : |deriv S t| * ‖L‖ ≤ 2 * η⁻¹ :=
      mul_le_mul ((h.slope t).trans (by linarith)) hL (norm_nonneg _) zero_le_two
    exact (mul_le_of_le_one_left (by positivity) (h.range s).2).trans h2
  have h3 : ‖η⁻¹ • proj 2‖ ≤ η⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη)]
    exact mul_le_of_le_one_right (by positivity) (norm_proj_le 2)
  have h4 : ‖-η⁻¹ • proj 2‖ ≤ η⁻¹ := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη)]
    exact mul_le_of_le_one_right (by positivity) (norm_proj_le 2)
  refine (norm_add_le _ _).trans ((add_le_add (h1 _ _ _ h4) (h1 _ _ _ h3)).trans_eq ?_)
  rw [div_eq_mul_inv]
  ring

/-- The cutoff along the axis vanishes outside the interval, with its derivative. -/
theorem along_out (h : IsStep S κ) (hη : 0 < η) (hx : x 2 ∉ Icc a b) :
    along S η a b x = 0 ∧ fderiv ℝ (along S η a b) x = 0 := by
  have h1 : (x 2 - a) / η ≤ 0 ∨ (b - x 2) / η ≤ 0 := by
    by_contra! h2
    rw [div_pos_iff_of_pos_right hη, div_pos_iff_of_pos_right hη] at h2
    exact hx ⟨by linarith [h2.1], by linarith [h2.2]⟩
  rw [(hasFDerivAt_along h x).fderiv, along]
  rcases h1 with h1 | h1
  · rw [h.left _ h1, h.flat _ (.inl h1)]
    simp
  · rw [h.left _ h1, h.flat _ (.inl h1)]
    simp

theorem along_in (h : IsStep S κ) (hη : 0 < η) (h1 : a + η ≤ x 2) (h2 : x 2 ≤ b - η) :
    along S η a b x = 1 := by
  rw [along, h.right _ ((one_le_div₀ hη).mpr (by linarith)),
    h.right _ ((one_le_div₀ hη).mpr (by linarith)), one_mul]

/-- The derivative of the Newton potential away from its pole. -/
theorem norm_source_le (hd : 0 < d) (hx : d / 2 ≤ ‖x - y‖) :
    source (d / 4) (x - y) = ‖x - y‖⁻¹ ∧
      ‖fderiv ℝ (fun x => source (d / 4) (x - y)) x‖ ≤ (‖x - y‖⁻¹) ^ 2 := by
  have h4 : 0 < d / 4 := by positivity
  have hxy : x ≠ y := fun he => by
    rw [he, sub_self, norm_zero] at hx
    linarith
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  refine ⟨Chain.source_eq h4 (by linarith), ?_⟩
  have h1 : (fun x => source (d / 4) (x - y)) =ᶠ[𝓝 x] fun x => ‖x - y‖⁻¹ := by
    have h2 : ∀ᶠ w : Space in 𝓝 x, 3 / 2 * (d / 4) < ‖w - y‖ :=
      ((continuous_id.sub continuous_const).norm.tendsto x).eventually_const_lt (by
        change _ < ‖x - y‖
        linarith)
    exact h2.mono fun w hw => Chain.source_eq h4 hw.le
  rw [h1.fderiv_eq, (Tensor.hasFDerivAt_inv_norm hxy).fderiv, norm_smul, innerSL_apply_norm,
    norm_neg, norm_pow, norm_inv, norm_norm]
  refine le_of_eq ?_
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Trial
end

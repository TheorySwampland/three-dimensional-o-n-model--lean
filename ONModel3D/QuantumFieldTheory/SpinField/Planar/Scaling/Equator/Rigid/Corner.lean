module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Exhaust
public import UniqueCFT.Analysis.Modular.Logarithm.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mixed slope of two modular orbits. A finite logarithmic
moment suffices. The real-space identity can be transported in a
different frame before one evaluates it on the given vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm Projection.Axis Filter MeasureTheory Set
open scoped Topology InnerProductSpace Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A B C D : ClosedSubmodule ℝ E} {x : E}

open Classical in
def evolution (A : ClosedSubmodule ℝ E) (t : ℝ) : E →ₗᵢ[ℂ] E :=
  if h : ∃ S : StandardSubspace E, S.toClosedSubmodule = A then motion h.choose t
  else LinearIsometry.id

theorem evolution_standard (S : StandardSubspace E) (t : ℝ) :
    evolution S.toClosedSubmodule t = motion S t := by
  have h : ∃ T : StandardSubspace E, T.toClosedSubmodule = S.toClosedSubmodule := ⟨S, rfl⟩
  rw [evolution, dite_eq_left h, StandardSubspace.toClosedSubmodule_inj.mp h.choose_spec]

theorem evolution_zero (A : ClosedSubmodule ℝ E) (x : E) : evolution A 0 x = x := by
  unfold evolution
  split
  · exact motion_zero _ _
  · rfl

theorem evolution_inverse (A : ClosedSubmodule ℝ E) (s : ℝ) (x : E) :
    evolution A (-s) (evolution A s x) = x := by
  unfold evolution
  split
  · rw [← motion_add, neg_add_cancel, motion_zero]
  · rfl

theorem finiteForm_standard (S : StandardSubspace E) (x : E) :
    FiniteForm S.toClosedSubmodule x ↔ IntegrableOn (gap S x) (Ioi 0) := by
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [resolvent, gap, value_standard S x ht]

open Complex

theorem Endpoint.derivative (h : Endpoint A x) :
    HasDerivAt (fun t => ⟪x, evolution A t x⟫_ℂ) (I * (form A x : ℂ)) 0 := by
  obtain ⟨S, rfl⟩ := h.standard
  simp_rw [form_standard, evolution_standard]
  exact hasDerivAt_motion S x ((finiteForm_standard S x).mp h.finite)

theorem Endpoint.slope (h : Endpoint A x) :
    Tendsto (fun t => (⟪x, evolution A t x⟫_ℂ).im / t) (𝓝[>] 0) (𝓝 (form A x)) := by
  have hx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  have hd := imCLM.hasFDerivAt.comp_hasDerivAt 0 h.derivative
  simpa only [Function.comp_apply, zero_add, evolution_zero, imCLM_apply, hx,
    ofReal_im, sub_zero, smul_eq_mul, div_eq_inv_mul, mul_im, I_im, I_re, zero_mul, one_mul, zero_add,
    ofReal_re] using hd.tendsto_slope_zero_right

theorem Endpoint.displacement (h : Endpoint A x) :
    Tendsto (fun t => ‖x - evolution A t x‖ ^ 2 / t) (𝓝[>] 0) (𝓝 0) := by
  have hx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  have hh := (reCLM.hasFDerivAt.comp_hasDerivAt 0 h.derivative).tendsto_slope_zero_right.const_mul (-2)
  simp only [Function.comp_apply, zero_add, evolution_zero, reCLM_apply, hx, ofReal_re,
    smul_eq_mul, mul_re, I_im, I_re, zero_mul, ofReal_im, mul_zero, sub_zero] at hh
  apply hh.congr
  intro t
  rw [norm_sub_sq (𝕜 := ℂ), LinearIsometry.norm_map]
  change -2 * (t⁻¹ * ((⟪x, evolution A t x⟫_ℂ).re - ‖x‖ ^ 2)) =
    (‖x‖ ^ 2 - 2 * (⟪x, evolution A t x⟫_ℂ).re + ‖x‖ ^ 2) / t
  ring

theorem Endpoint.mixed (h : Endpoint A x) (k : Endpoint B x) :
    Tendsto (fun t => (⟪evolution A t x, evolution B t x⟫_ℂ).im / t)
      (𝓝[>] 0) (𝓝 (form B x - form A x)) := by
  have hv : Tendsto
      (fun t => (⟪x - evolution A t x, x - evolution B t x⟫_ℂ).im / t)
      (𝓝[>] 0) (𝓝 0) := by
    have hu := h.displacement.add k.displacement
    rw [add_zero] at hu
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, ← add_div]
    apply div_le_div_of_nonneg_right _ hp.le
    refine (abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact (show ∀ a b : ℝ, a * b ≤ a ^ 2 + b ^ 2 from fun a b => by
      nlinarith only [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]) _ _
  have hd := (k.slope.sub h.slope).add hv
  rw [add_zero] at hd
  apply hd.congr
  intro t
  have he : (⟪evolution A t x, x⟫_ℂ).im = -(⟪x, evolution A t x⟫_ℂ).im := by
    rw [← conj_im, inner_conj_symm]
  have hx : (⟪x, x⟫_ℂ).im = 0 := by simp [inner_self_eq_norm_sq_to_K, sq]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, sub_im, sub_im, sub_im, he, hx]
  ring

/-- A weak form of the equality of two relative modular motions. -/
def Ratio (A B C D : ClosedSubmodule ℝ E) : Prop :=
  ∀ (t : ℝ) (x : E), ⟪evolution A t x, evolution B t x⟫_ℂ =
    ⟪evolution C t x, evolution D t x⟫_ℂ

theorem ratio_of_motion (h : ∀ (t : ℝ) (x : E),
    evolution A t (evolution B (-t) x) = evolution C t (evolution D (-t) x)) :
    Ratio A B C D := by
  intro t x
  have he := h (-t) x
  rw [neg_neg] at he
  rw [← (evolution A (-t)).inner_map_map, ← (evolution C (-t)).inner_map_map
    (evolution C t x) (evolution D t x), evolution_inverse, evolution_inverse, he]

theorem Ratio.scalar (hr : Ratio A B C D) (ha : Endpoint A x) (hb : Endpoint B x)
    (hc : Endpoint C x) (hd : Endpoint D x) :
    form A x + form D x = form B x + form C x := by
  have h := tendsto_nhds_unique_of_eventuallyEq (ha.mixed hb) (hc.mixed hd)
    (Eventually.of_forall fun s => congrArg (fun z : ℂ => z.im / s) (hr s x))
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end

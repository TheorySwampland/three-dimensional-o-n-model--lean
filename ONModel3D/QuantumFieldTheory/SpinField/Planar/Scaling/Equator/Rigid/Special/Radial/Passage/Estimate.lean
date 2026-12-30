module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The middle heat bound controls every division of the time interval.
At its two ends the regularized matrix elements converge on the smooth
vector on one side. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → Motion H} {heat : ℝ → H →L[ℂ] H}
    (Φ : Heated U heat J) (hc : Clock U heat)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)
    (hr : ∀ h a, 0 < a → ∀ v w, ⟪v,Φ.op h a a w⟫_ℂ = ⟪Φ.op h a a v,w⟫_ℂ)
    {e a b s x C : ℝ}

include hc in
omit [CompleteSpace H] in
theorem op_shorten (h : J) (hs : 0 < s) (ha : s ≤ a) (hb : s ≤ b) :
    ‖Φ.op h a b‖ ≤ ‖Φ.op h s s‖ := by
  have hl := Φ.left h hs (hs.trans_le hb) (sub_nonneg.mpr ha)
  have ht := Φ.right h hs hs (sub_nonneg.mpr hb)
  rw [sub_add_cancel] at hl ht
  rw [← hl,← ht]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (hc.contract _ (sub_nonneg.mpr ha))).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hc.contract _ (sub_nonneg.mpr hb)))

include hc in
omit [CompleteSpace H] in
theorem bridge_bound (h : J) (u v : H) (hb : 0 < b) (he : 0 < e) (hx : x ∈ Icc (0:ℝ) b)
    (hC : ∀ s ∈ Ioc (0:ℝ) 1, s^3 * ‖Φ.op h s s‖ ≤ C) :
    (min x (b-x))^3 * ‖bridge Φ h u v b e x‖ ≤ (b+1)^3 * ‖u‖ * ‖v‖ * C := by
  have hc₀ := (by simpa using hC 1 ⟨one_pos,le_rfl⟩ : ‖Φ.op h 1 1‖ ≤ C)
  have : 0 ≤ C := (norm_nonneg _).trans hc₀
  have hx₀ : 0 ≤ min x (b-x) := le_min hx.1 (sub_nonneg.mpr hx.2)
  rcases hx₀.eq_or_lt with hz | hp
  · rw [← hz,zero_pow (by decide : 3 ≠ 0),zero_mul]
    positivity
  let s := min x (b-x) / (b+1)
  have hs : 0 < s := by unfold s; positivity
  have hs₁ : s ≤ 1 := (div_le_one (by positivity)).mpr
    ((min_le_left _ _).trans (hx.2.trans (le_add_of_nonneg_right zero_le_one)))
  have hs₂ : s ≤ min x (b-x) := div_le_self hx₀ (le_add_of_nonneg_left hb.le)
  have h₁ := op_shorten Φ hc h hs
    ((hs₂.trans (min_le_left _ _)).trans (le_add_of_nonneg_left he.le))
    ((hs₂.trans (min_le_right _ _)).trans (le_add_of_nonneg_left he.le))
  have h₂ : ‖bridge Φ h u v b e x‖ ≤ ‖u‖ * (‖Φ.op h s s‖ * ‖v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((Φ.op h (e+x) (e+(b-x))).le_of_opNorm_le h₁ v) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hx₀ 3)).trans ?_
  have heq : min x (b-x) = s * (b+1) := (div_mul_cancel₀ _ (by positivity : b+1 ≠ 0)).symm
  calc
    _ = (b+1)^3 * ‖u‖ * ‖v‖ * (s^3 * ‖Φ.op h s s‖) := by rw [heq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC s ⟨hs,hs₁⟩) (by positivity)

theorem bridge_zero (h : J) (u v : H) (hb : 0 < b) :
    Tendsto (fun e => bridge Φ h u v b e 0) (𝓝[>] 0)
      (𝓝 ⟪u,Φ.field hc h ⟨heat b v,hc.regular _ hb v⟩⟫_ℂ) := by
  refine (tendsto_const_nhds.inner (𝕜 := ℂ) (Φ.field_tendsto hc h ⟨_,hc.regular _ hb v⟩)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [bridge,add_zero,sub_zero,add_comm e b,← Φ.right h he he hb.le]
  rfl

include hr hsym in
theorem bridge_end (h : J) (u v : H) (hb : 0 < b) :
    Tendsto (fun e => bridge Φ h u v b e b) (𝓝[>] 0)
      (𝓝 ⟪Φ.field hc h ⟨heat b u,hc.regular _ hb u⟩,v⟫_ℂ) := by
  refine ((Φ.field_tendsto hc h ⟨_,hc.regular _ hb u⟩).inner (𝕜 := ℂ) tendsto_const_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [bridge,sub_self,add_zero,add_comm e b,← Φ.left h he he hb.le]
  exact ((hr h e he _ v).symm.trans (hsym b hb u _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

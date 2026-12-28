module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Support

/-! Approximate the projected reference vector by one orbit vector.
On this sector the nearest point carries the full projected mass of
the reference vector, even without an optimizing operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : StarSubalgebra ℝ (E →L[ℝ] E)} {U V : E →L[ℝ] E} {t : ℝ}
    {x y z Ω : E}
variable {F : ℕ → E →L[ℝ] E} {ε : ℝ}

theorem Supports.generated (h : Supports A Ω z x) (hf : ∀ n, F n ∈ A)
    (hb : ∀ n, ‖F n‖ ≤ 1) (hx : Tendsto (fun n => F n Ω) atTop (𝓝 x))
    (hy : y ∈ sector A z) (he : 0 < ε) :
    ∀ᶠ n in atTop, ⟪y,defect (F n) Ω⟫_ℝ ≤ ε := by
  let δ := ε/2/(‖Ω‖+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨_,⟨V,hV,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp
    (show y ∈ closure (orbit A z : Set E) from hy) δ hd
  rw [dist_eq_norm] at hv
  filter_upwards [h.vanish hf hb hx (adjoint_mem hV) (half_pos he)] with n hn
  rw [V.adjoint_inner_right] at hn
  have hu : ‖defect (F n) Ω‖ ≤ ‖Ω‖+1 :=
    (defect_le (hb n) Ω).trans (lt_add_one _).le
  have ht := (abs_real_inner_le_norm (y-V z) (defect (F n) Ω)).trans
    (mul_le_mul hv.le hu (norm_nonneg _) hd.le)
  rw [show δ * (‖Ω‖ + 1) = ε/2 from div_mul_cancel₀ _ (by positivity),
    inner_sub_left] at ht
  linarith only [hn, (abs_le.mp ht).2]

theorem Supports.saturates (h : Supports A Ω z x) (hx : x ∈ closure (disk A Ω)) :
    ‖projection A z Ω‖^2 ≤ ‖projection A z x‖^2 := by
  obtain ⟨u,hu,hx⟩ := mem_closure_iff_seq_limit.mp hx
  choose F hF hb hf using (show ∀ n, ∃ U ∈ A, ‖U‖ ≤ 1 ∧ U Ω = u n from hu)
  have he : Tendsto (fun n => F n Ω) atTop (𝓝 x) := by simpa only [hf] using! hx
  have hl := (tendsto_const_nhds (x := ‖projection A z Ω‖^2)).sub
    ((((projection A z).continuous.tendsto _).comp he).norm.pow 2)
  refine le_of_forall_pos_le_add fun ε he' => ?_
  have hd : ‖projection A z Ω‖^2 - ‖projection A z x‖^2 ≤ ε := by
    refine le_of_tendsto hl ?_
    filter_upwards [h.generated hF hb he (projects A z Ω) he'] with n hn
    rw [reduced (hF n)] at hn
    exact hn
  linarith only [hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

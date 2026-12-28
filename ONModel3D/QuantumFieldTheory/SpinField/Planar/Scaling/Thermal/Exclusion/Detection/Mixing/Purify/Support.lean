module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Perturb

/-! A maximizing sequence for a supporting functional exhausts the
reference vector in every direction generated from the residual. First
let the sequence approach the support plane, then remove the variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : StarSubalgebra ℝ (E →L[ℝ] E)} {U V : E →L[ℝ] E} {t : ℝ}
    {x y z Ω : E}

theorem Supports.scale {B : ℝ} (h : Supports A Ω z x)
    (hU : U ∈ A) (hB : 0 < B) (hb : ‖U‖ ≤ B) :
    ⟪z,U Ω⟫_ℝ ≤ B * ⟪z,x⟫_ℝ := by
  have hn : ‖B⁻¹ • U‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hB,mul_one]
    exact hb
  have he := h _ (A.smul_mem hU B⁻¹) hn
  rwa [smul_apply,real_inner_smul_right,inv_mul_le_iff₀ hB] at he

theorem Supports.variation (h : Supports A Ω z x)
    (hU : U ∈ A) (hu : ‖U‖ ≤ 1) (hV : V ∈ A) (ht : 0 < t) :
    t * ⟪z,V (defect U Ω)⟫_ℝ ≤
      (⟪z,x⟫_ℝ - ⟪z,U Ω⟫_ℝ) + t * (t * (‖V‖^2 * ⟪z,x⟫_ℝ)) := by
  have he := h.scale (perturb_mem hU hV t) (cost_pos _ _) (perturb_le hu V ht.le)
  change ⟪z,U Ω + t • V (defect U Ω)⟫_ℝ ≤ _ at he
  rw [inner_add_right,real_inner_smul_right,cost] at he
  linarith only [he]

variable {F : ℕ → E →L[ℝ] E}

theorem Supports.vanish (h : Supports A Ω z x) (hf : ∀ n, F n ∈ A)
    (hb : ∀ n, ‖F n‖ ≤ 1) (hx : Tendsto (fun n => F n Ω) atTop (𝓝 x))
    (hV : V ∈ A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ⟪z,V (defect (F n) Ω)⟫_ℝ ≤ ε := by
  have ht : Tendsto (fun t : ℝ => t * (‖V‖^2 * ⟪z,x⟫_ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using!
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).mul_const
        (‖V‖^2 * ⟪z,x⟫_ℝ)
  obtain ⟨t,ht',hp⟩ := ((ht.eventually_lt_const he).and self_mem_nhdsWithin).exists
  change 0 < t at hp
  have hs := ((tendsto_const_nhds (x := ⟪z,x⟫_ℝ)).sub
    ((tendsto_const_nhds (x := z)).inner hx)).add_const
      (t * (t * (‖V‖^2 * ⟪z,x⟫_ℝ)))
  rw [sub_self,zero_add] at hs
  filter_upwards [hs.eventually_le_const (mul_lt_mul_of_pos_left ht' hp)] with n hn
  exact le_of_mul_le_mul_left ((h.variation (hf n) (hb n) hV hp).trans hn) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

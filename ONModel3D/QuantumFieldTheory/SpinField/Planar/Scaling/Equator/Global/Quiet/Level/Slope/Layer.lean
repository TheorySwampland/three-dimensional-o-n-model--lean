module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Limit
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A set function of disks with a varying boundary, averaged over the
radius. When it is monotone, Lipschitz, round, and depends on the centre
and on two separated changes only to first order, its first variation in
any profile is the mean of the profile times the radial derivative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Filter MeasureTheory Set
open scoped Topology

/-- Values ρ r f of a set function on the region below the profile r + f. -/
structure Layer (ρ : ℝ → C(Circle, ℝ) → ℝ) (α β δ : ℝ) : Prop where
  pos : 0 < δ
  mono : ∀ r ∈ Ioo α β, ∀ f g, ‖f‖ < δ → ‖g‖ < δ → f ≤ g → ρ r f ≤ ρ r g
  turn : ∀ r ∈ Ioo α β, ∀ c f, ‖f‖ < δ → ρ r (turned c f) = ρ r f
  shift : ∀ r ∈ Ioo α β, ∀ c : ℝ, r + c ∈ Ioo α β → ∀ f, ‖f‖ < δ →
    ‖f + ContinuousMap.const _ c‖ < δ → ρ r (f + ContinuousMap.const _ c) = ρ (r + c) f
  lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioo α β, ∀ f g, ‖f‖ < δ → ‖g‖ < δ → |ρ r f - ρ r g| ≤ C * ‖f - g‖
  move : ∀ f v, ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r ∈ Ioo α β,
    ρ r (h • (f + tilt v) - ContinuousMap.const _ (ε*h)) ≤ ρ r (h • f) ∧
      ρ r (h • f) ≤ ρ r (h • (f + tilt v) + ContinuousMap.const _ (ε*h))

variable {ρ : ℝ → C(Circle, ℝ) → ℝ} {α β δ : ℝ} {η : ℝ → ℝ}

/-- The averaged difference quotient. -/
noncomputable def variation (ρ : ℝ → C(Circle, ℝ) → ℝ) (η : ℝ → ℝ) (h : ℝ) (f : C(Circle, ℝ)) : ℝ :=
  h⁻¹ * ∫ r, η r * (ρ r (h • f) - ρ r 0)

namespace Layer

variable (L : Layer ρ α β δ)

include L

omit L in
private theorem small (hδ : 0 < δ) (f : C(Circle, ℝ)) : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖h • f‖ < δ := by
  have ht : Tendsto (fun h : ℝ => ‖h • f‖) (𝓝 0) (𝓝 ‖(0:ℝ) • f‖) :=
    (show Continuous fun h : ℝ => ‖h • f‖ by fun_prop).tendsto 0
  rw [zero_smul, norm_zero] at ht
  exact (ht.mono_left nhdsWithin_le_nhds).eventually_lt_const hδ

private theorem continuousOn {f : C(Circle, ℝ)} (hf : ‖f‖ < δ) :
    ContinuousOn (fun r => ρ r f) (Ioo α β) := by
  obtain ⟨C,hC₀,hC⟩ := L.lip
  refine Metric.continuousOn_iff.mpr fun r hr ε hε => ?_
  let d := min (δ - ‖f‖) (ε/(C+1))
  have hd : 0 < d := lt_min (sub_pos.mpr hf) (by positivity)
  refine ⟨d,hd,fun s hs hsr => ?_⟩
  have hn : ‖(ContinuousMap.const Circle (s-r) : C(Circle, ℝ))‖ ≤ |s-r| :=
    (ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun _ => le_rfl
  rw [Real.dist_eq] at hsr
  have h₁ : ‖f + ContinuousMap.const _ (s-r)‖ < δ := by
    linarith only [norm_add_le f (ContinuousMap.const _ (s-r)),hn,hsr.trans_le (min_le_left (δ - ‖f‖) (ε/(C+1)))]
  have h₂ := L.shift r hr (s-r) (by rwa [add_sub_cancel]) f hf h₁
  rw [add_sub_cancel] at h₂
  rw [Real.dist_eq, ← h₂]
  refine (hC r hr _ _ h₁ hf).trans_lt ?_
  rw [add_sub_cancel_left]
  have h₃ := hsr.trans_le (min_le_right (δ - ‖f‖) (ε/(C+1)))
  rw [lt_div_iff₀ (by positivity)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hn hC₀
  linarith only [h₃,h₄,abs_nonneg (s-r)]

private theorem integrable (hη : Continuous η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Ioo α β) {f : C(Circle, ℝ)} (hf : ‖f‖ < δ) :
    Integrable fun r => η r * ρ r f := by
  have hcont : Continuous fun r => η r * ρ r f := by
    refine continuous_iff_continuousAt.mpr fun r => ?_
    by_cases hr : r ∈ tsupport η
    · exact hη.continuousAt.mul ((L.continuousOn hf).continuousAt (isOpen_Ioo.mem_nhds (hs hr)))
    · have he : (fun r => η r * ρ r f) =ᶠ[𝓝 r] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hr] with s hs'
        rw [image_eq_zero_of_notMem_tsupport hs', zero_mul]
      exact continuousAt_const.congr he.symm
  exact hcont.integrable_of_hasCompactSupport hc.mul_right

private theorem variation_sub (hη : Continuous η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Ioo α β) {f g : C(Circle, ℝ)} {h : ℝ} (hf : ‖h • f‖ < δ) (hg : ‖h • g‖ < δ) :
    variation ρ η h f - variation ρ η h g = h⁻¹ * ∫ r, η r * (ρ r (h • f) - ρ r (h • g)) := by
  have h0 : ‖(0 : C(Circle, ℝ))‖ < δ := by rw [norm_zero]; exact L.pos
  have i₁ := L.integrable hη hc hs hf
  have i₂ := L.integrable hη hc hs hg
  have i₀ := L.integrable hη hc hs h0
  rw [variation, variation, ← mul_sub]
  congr 1
  simp only [mul_sub]
  rw [integral_sub i₁ i₀, integral_sub i₂ i₀, integral_sub i₁ i₂]
  ring

end Layer
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

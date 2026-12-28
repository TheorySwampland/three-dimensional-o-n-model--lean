module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Reduction

/-! A nonvanishing scalar matrix element detects an eigenvector of
the restricted radial flow. A one-dimensional threshold then
gives the normalized channel on the entire invariant subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Filter Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p : ℝ} {H : Submodule ℝ (Space G Δ)}
    {x y : Space G Δ} {c : ℝ}
    (h : Stable H) (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : FiniteDimensional ℝ (Band G Δ p))
include h hc hb hf

theorem Stable.detect (hp : 0 ≤ p) (hy : y ∈ H)
    (ht : Tendsto (fun t => ⟪x,normalized G Δ p t y⟫_ℝ) (𝓝[>] 0) (𝓝 c))
    (hn : c ≠ 0) :
    ∃ d ≤ p, ∃ z ∈ H, Eigen G Δ d z ∧ z ≠ 0 := by
  by_contra! hzero
  have hz : y ∈ (Band G Δ p)ᗮ := by
    refine h.reduce hc hb hf hy ?_
    intro d hd z hz he
    rw [hzero d hd z hz he,inner_zero_left]
  have hl := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) (Threshold.vanish hc hb hp hz)
  rw [inner_zero_right] at hl
  exact hn (tendsto_nhds_unique ht hl)

theorem Stable.line (hx : x ∈ H) (he : Eigen G Δ p x) (hn : x ≠ 0)
    (hr : ∀ d ≤ p, ∀ y ∈ H, Eigen G Δ d y → ∃ a : ℝ, y = a • x) :
    ∃ v ∈ H, Eigen G Δ p v ∧ ⟪v,v⟫_ℝ = 1 ∧ H ≤ sector p v := by
  let v := ‖x‖⁻¹ • x
  have hv := H.smul_mem ‖x‖⁻¹ hx
  have h₀ := norm_pos_iff.mpr hn
  have hu : ⟪v,v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,norm_smul_of_nonneg (inv_pos.mpr h₀).le,
      inv_mul_cancel₀ h₀.ne',one_pow]
  refine ⟨v,hv,?_,hu,?_⟩
  · intro t ht
    unfold v
    rw [map_smul,he t ht,smul_comm]
  intro w hw
  refine h.reduce hc hb hf (H.sub_mem hw (H.smul_mem ⟪w,v⟫_ℝ hv)) ?_
  intro d hd y hy hy'
  obtain ⟨a,rfl⟩ := hr d hd y hy hy'
  have hv' : x = ‖x‖ • v := (smul_inv_smul₀ h₀.ne' x).symm
  rw [hv',real_inner_smul_left,real_inner_smul_left,inner_sub_right,
    real_inner_smul_right,hu,real_inner_comm v w,mul_one,sub_self,mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end

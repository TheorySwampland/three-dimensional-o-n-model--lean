module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Trace

/-! # Uniqueness of the coefficient of a simple radial pole -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

open Gap.Free.Multipole (Expansion Bounded)

theorem residue {f g : Space → ℝ} {R : ℝ}
    (hr : 0 < R) (hg : Bounded g R) (he : Expansion f g R) :
    ∃ c : ℝ, ∀ u : Space, ‖u‖ = 1 → ∀ a : ℝ,
      Tendsto (fun t : ℝ => t * f (t • u)) (𝓝[>] 0) (𝓝 a) → a = c := by
  obtain ⟨A,B,C,h⟩ := he
  refine ⟨A,fun u hu a ha => ?_⟩
  have h₀ := ha.sub (hg.read hr (show 1 ≠ 0 by decide) hu)
  simp only [pow_one,sub_zero,← mul_sub] at h₀
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz : C u = 0 := by
    have h₁ := (((ht.pow 2).const_mul A).add (ht.const_mul (B u))).add_const (C u)
    have h₂ := (ht.pow 2).mul h₀
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,zero_add] at h₁ h₂
    refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have hh := h u hu t ht.1 ht.2
    rw [Gap.Free.Multipole.Poly] at hh
    rw [← hh]
    ring
  have hb : B u = 0 := by
    have h₁ := (ht.const_mul A).add_const (B u)
    have h₂ := ht.mul h₀
    rw [mul_zero,zero_add] at h₁
    rw [zero_mul] at h₂
    refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have hh := h u hu t ht.1 ht.2
    rw [Gap.Free.Multipole.Poly,hz] at hh
    apply mul_left_cancel₀ ht.1.ne'
    linarith only [hh]
  refine tendsto_nhds_unique_of_eventuallyEq h₀ (tendsto_const_nhds (x := A)) ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have hh := h u hu t ht.1 ht.2
  rw [Gap.Free.Multipole.Poly,hz,hb] at hh
  apply mul_left_cancel₀ (sq_pos_of_pos ht.1).ne'
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Series
import Mathlib.Analysis.Normed.Group.Tannery

/-! Equality of the physical series on any common punctured real filter determines every insertion coefficient, including the constant term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component

open Finset Filter
open scoped Topology Classical

variable {ℓ : Filter ℝ} [ℓ.NeBot] {u v : ℕ → ℝ} {k : ℝ}

theorem first_zero (hℓ : ℓ ≤ 𝓝[≠] 0)
    (h : ∀ᶠ x in ℓ, HasSum (fun i => x^i * u i) 0) : u 0 = 0 := by
  have hn : ∀ᶠ x in ℓ, x ≠ 0 := hℓ self_mem_nhdsWithin
  obtain ⟨z,hz,he⟩ := (hn.and h).exists
  have ht : Tendsto id ℓ (𝓝 (0:ℝ)) := hℓ.trans nhdsWithin_le_nhds
  have hf (i : ℕ) : Tendsto (fun x => x^i * u i) ℓ (𝓝 ((0:ℝ)^i * u i)) :=
    (ht.pow i).mul_const _
  have hb : ∀ᶠ x in ℓ, ∀ i, ‖x^i * u i‖ ≤ ‖z^i * u i‖ := by
    filter_upwards [ht.norm.eventually_le_const
      (show ‖(0:ℝ)‖ < ‖z‖ by rw [norm_zero]; exact norm_pos_iff.mpr hz)] with x hx i
    rw [norm_mul,norm_mul,norm_pow,norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx i) (norm_nonneg _)
  have h₀ : (∑' i : ℕ, (0:ℝ)^i * u i) = u 0 := by
    rw [tsum_eq_single 0,pow_zero,one_mul]
    exact fun i hi => by rw [zero_pow hi,zero_mul]
  have hv := tendsto_tsum_of_dominated_convergence (f := fun x i => x^i * u i)
    (g := fun i => (0:ℝ)^i * u i) he.summable.norm hf hb
  rw [h₀] at hv
  exact tendsto_nhds_unique hv (tendsto_const_nhds.congr' (h.mono fun _ hx => hx.tsum_eq.symm))

theorem terms_zero (hℓ : ℓ ≤ 𝓝[≠] 0)
    (h : ∀ᶠ x in ℓ, HasSum (fun i => x^i * u i) 0) (n : ℕ) : u n = 0 := by
  induction n generalizing u with
  | zero => exact first_zero hℓ h
  | succ n ih =>
    have hu := first_zero hℓ h
    refine ih (u := fun i => u (i+1)) ?_
    have hn : ∀ᶠ x in ℓ, x ≠ 0 := hℓ self_mem_nhdsWithin
    filter_upwards [h,hn] with x hx he
    rw [← hasSum_nat_add_iff' 1,sum_range_one,pow_zero,one_mul,hu,sub_zero] at hx
    have ht := hx.mul_left x⁻¹
    rw [mul_zero] at ht
    exact ht.congr_fun fun i => by rw [pow_succ',mul_assoc,inv_mul_cancel_left₀ he]

theorem terms_eq (hℓ : ℓ ≤ 𝓝[≠] 0)
    (h : ∀ᶠ x in ℓ, ∃ y : ℝ, HasSum (fun i => x^i * u i) y ∧
      HasSum (fun i => x^i * v i) (k*y)) (n : ℕ) : v n = k*u n := by
  apply sub_eq_zero.mp
  refine terms_zero (u := fun i => v i - k*u i) hℓ ?_ n
  filter_upwards [h] with x hx
  obtain ⟨y,hu,hv⟩ := hx
  have ht := hv.sub (hu.mul_left k)
  rw [sub_self] at ht
  exact ht.congr_fun fun i => by rw [mul_sub,mul_left_comm k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Decay.Rate

/-! A fixed finite observation has a summable terminal residual. Allow an arbitrary cofinal sequence of physical tower heights and divide by the common pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Decay

open Network Network.Flow Finset Filter
open Letter.Period.Magnetic.Placement (loss loss_nonneg)
open Precision.Raise (shrinkCost)
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {κ : Type} {F : Frame κ} {η θ : Wide}
    {m M i j : ℕ} {A B r : ℝ}

local notation "W" => (width m:ℝ)
set_option maxHeartbeats 800000

variable {ι : Type*} {f : Filter ι} {N : ι → ℕ} {p x z : ι → ℝ}

theorem rate_zero (hb : 2 ≤ W) (hj : i < M) (hN : Tendsto N f atTop) :
    Tendsto (fun n => (W^i)^(N n) * ((W^M)⁻¹)^(N n)) f (𝓝 0) := by
  have h₁ : 1 < W := one_lt_two.trans_le hb
  have h₂ : 0 ≤ W^i*(W^M)⁻¹ :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
  have h₃ : W^i*(W^M)⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one (pow_pos (zero_lt_one.trans h₁) _)]
    exact pow_lt_pow_right₀ h₁ hj
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one h₂ h₃).comp hN
  simpa only [Function.comp_def,mul_pow] using h

theorem pressure (hb : 2 ≤ W) (hj : i < M)
    (hN : Tendsto N f atTop) (hp : Tendsto p f (𝓝 1)) (hz : Tendsto z f (𝓝 r))
    (hx : ∀ᶠ n in f, |x n - z n / p n| ≤ A * ((W^i)^(N n) * ((W^M)⁻¹)^(N n)) / |p n|) :
    Tendsto x f (𝓝 r) := by
  have h := ((rate_zero hb hj hN).const_mul A).div hp.abs (abs_ne_zero.mpr one_ne_zero)
  rw [mul_zero,zero_div] at h
  have h₀ : Tendsto (fun n => x n - z n / p n) f (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h)
    filter_upwards [hx] with n hn
    rw [Real.norm_eq_abs]
    exact hn
  have h₁ := h₀.add (hz.div hp one_ne_zero)
  rw [zero_add,div_one] at h₁
  exact h₁.congr fun n => sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Decay
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Choice.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the polygon before fixing either the amplitude or the error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse
open Front (mask mask_valid)

open Potential (opening)
open UniqueCFT.Geometry.Crown (cut)

private theorem contraction (z P : ℝ) : ∀ᶠ j : ℕ in atTop,
    exp (-(j:ℝ)) + P * opening z j ^ (1/32:ℝ) ≤ 1/2 := by
  have hp : Tendsto (fun j => opening z j ^ (1/32:ℝ)) atTop (𝓝 0) := by
    have hb := (Potential.opening_valid (le_refl (exp z))).small
    simpa only [zero_rpow (by norm_num : (1/32:ℝ) ≠ 0)] using
      (hb.mono_right nhdsWithin_le_nhds).rpow_const
        (.inr (by norm_num : (0:ℝ) ≤ 1/32))
  have hh := (Window.arm_tendsto.mono_right nhdsWithin_le_nhds).add (hp.const_mul P)
  rw [mul_zero,add_zero] at hh
  exact hh.eventually_le_const (by norm_num : (0:ℝ) < 1/2)

theorem choice (z : ℝ) (n₀ : ℕ) {C F : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F) :
    let b := Potential.opening z
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ j : ℕ in atTop,
      let v := length (b j)
      let w := length (b (2*j))
      ∃ n : ℕ, n₀ ≤ n ∧ 2 ≤ n ∧ w ∈ Ioc (0:ℝ) 1 ∧ 1000 ≤ (n:ℝ)*w ∧ w ≤ v ∧ b j ≤ cut n ∧
        ∀ A δ : ℝ, 1 ≤ A → 0 ≤ δ →
          w/v * (A*w^(-1/4:ℝ)+δ) +
            96*(C*(A*(n:ℝ)^(1/4:ℝ)+δ*(1+log ((n:ℝ)*w)))*(1+log ((n:ℝ)*w))/((n:ℝ)*w) +
              b j*(F*(n:ℝ)^4)) ≤ A*D*(b j)^(1/32:ℝ)+δ/2 := by
  let K := exp (1/4 - 3*z/32)
  refine ⟨exp (-3*z/64) + 96*(C*K + F*exp 4),by unfold K; positivity,?_⟩
  filter_upwards [mesh z n₀,contraction z (96*C*K),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z)] with j hmesh hc hz
  obtain ⟨n,h₀,h⟩ := hmesh
  refine ⟨n,h₀,h.sides,h.width,h.product,h.order,h.angle,?_⟩
  intro A δ hA hδ
  have he := h.edge_price hC hA hδ
  have hf := mul_le_mul_of_nonneg_left (h.seam_price hz) hF
  have hm := mul_le_mul_of_nonneg_right hc hδ
  have ha := mul_le_mul_of_nonneg_right hA (show 0 ≤ F * exp 4 * opening z j ^ (1/32:ℝ) by
    unfold opening
    positivity)
  have hu := short_price z j
  rw [← length_ratio z j] at hm
  dsimp only at he
  unfold K at hm ⊢
  linarith only [he,hf,hm,ha,congrArg (A * ·) hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end

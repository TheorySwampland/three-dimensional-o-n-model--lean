module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Taylor.Error
public import Mathlib.Analysis.Complex.Exponential
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Cancel.Derivative
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Cancel.Vanishing
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Taylor coefficient cancellation under exponential reflection -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Metric Set
open scoped Topology

/-- A local reflection identity for the function transfers exactly to each coefficient
moment of its Taylor polynomial up to the truncation order. -/
theorem cancel {f : ℂ → ℂ} {σ : ℂ} {N k : ℕ}
    (hd : DiffContOnCl ℂ f (ball 1 (3/2)))
    (hσ : ∀ᶠ z in 𝓝 (0 : ℂ), f (Complex.exp z) = σ * f (Complex.exp (-z)))
    (hk : k ≤ N) :
    ∑ j ∈ Finset.range (N + 1), (series f N).coeff j * (j : ℂ) ^ k =
      σ * ∑ j ∈ Finset.range (N + 1), (series f N).coeff j * (-(j : ℂ)) ^ k := by
  let P := series f N
  let g : ℂ → ℂ := fun z => P.eval (Complex.exp z) - σ * P.eval (Complex.exp (-z))
  have hc : ContinuousOn (fun z => ‖f z‖) (sphere (1 : ℂ) (3/2)) :=
    hd.continuousOn_ball.norm.mono sphere_subset_closedBall
  obtain ⟨B₀, hB₀⟩ := (isCompact_sphere (1 : ℂ) (3/2)).bddAbove_image hc
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hb (z : ℂ) (hz : z ∈ sphere 1 (3/2)) : ‖f z‖ ≤ B :=
    (hB₀ (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  let C := 6 * B * (2 / (3/2 : ℝ)) ^ (N + 1)
  have herr (w : ℂ) (hw : ‖w‖ ≤ 1/2) :
      ‖P.eval (Complex.exp w) - f (Complex.exp w)‖ ≤ C * ‖w‖ ^ (N + 1) := by
    have he := Complex.norm_exp_sub_one_le (hw.trans (by norm_num))
    have hz : ‖Complex.exp w - 1‖ ≤ 5/4 := he.trans (by linarith)
    calc
      _ ≤ 6 * B * (‖Complex.exp w - 1‖ / (3/2 : ℝ)) ^ (N + 1) :=
        series_error_point hd hb N hz
      _ ≤ 6 * B * (2 * ‖w‖ / (3/2 : ℝ)) ^ (N + 1) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right he (by norm_num)) _) (by positivity)
      _ = C * ‖w‖ ^ (N + 1) := by
        rw [show 2 * ‖w‖ / (3/2 : ℝ) = (2 / (3/2 : ℝ)) * ‖w‖ by ring, mul_pow]
        exact (mul_assoc _ _ _).symm
  have hlocal : ∀ᶠ z in 𝓝 (0 : ℂ), ‖g z‖ ≤ (C + ‖σ‖ * C) * ‖z‖ ^ (N + 1) := by
    filter_upwards [hσ, ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2)] with z hpar hz
    have hz' : ‖z‖ ≤ 1/2 := (by simpa [mem_ball, dist_zero_right] using hz :
      ‖z‖ < 1/2).le
    have hneg := herr (-z) (by simpa using hz')
    rw [norm_neg] at hneg
    let a := P.eval (Complex.exp z) - f (Complex.exp z)
    let b := P.eval (Complex.exp (-z)) - f (Complex.exp (-z))
    have hsplit : g z = a - σ * b := by
      dsimp only [g, a, b]
      rw [hpar]
      ring
    calc
      ‖g z‖ = ‖a - σ * b‖ := by rw [hsplit]
      _ ≤ ‖a‖ + ‖σ‖ * ‖b‖ := by simpa only [norm_mul] using norm_sub_le a (σ * b)
      _ ≤ C * ‖z‖ ^ (N + 1) + ‖σ‖ * (C * ‖z‖ ^ (N + 1)) :=
        add_le_add (herr z hz') (mul_le_mul_of_nonneg_left hneg (norm_nonneg _))
      _ = _ := by ring
  have hp : Differentiable ℂ (fun z : ℂ => P.eval (Complex.exp z)) :=
    P.differentiable.comp Complex.differentiable_exp
  have hm : Differentiable ℂ (fun z : ℂ => P.eval (Complex.exp (-z))) :=
    P.differentiable.comp (show Differentiable ℂ (fun z : ℂ => Complex.exp (-z)) by fun_prop)
  have hg := iteratedDeriv_eq_zero_of_local_bound
    (f := g) (hp.sub (hm.const_mul σ)) (Nat.lt_succ_iff.mpr hk) hlocal
  have hp' : iteratedDeriv k (fun z : ℂ => P.eval (Complex.exp z)) 0 =
      ∑ j ∈ Finset.range (N + 1), P.coeff j * (j : ℂ) ^ k := by
    simpa only [one_mul, mul_one] using iteratedDeriv_poly_exp P (series_degree f N) k 1
  have hm' : iteratedDeriv k (fun z : ℂ => P.eval (Complex.exp (-z))) 0 =
      ∑ j ∈ Finset.range (N + 1), P.coeff j * (-(j : ℂ)) ^ k := by
    simpa only [neg_one_mul, mul_neg_one] using iteratedDeriv_poly_exp P (series_degree f N) k (-1)
  dsimp only [g] at hg
  rw [iteratedDeriv_fun_sub hp.contDiff.contDiffAt (hm.const_mul σ).contDiff.contDiffAt,
    iteratedDeriv_const_mul_field, hp', hm', sub_eq_zero] at hg
  exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end

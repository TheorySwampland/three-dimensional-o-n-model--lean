module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Jets
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Jet
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Jets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity


/-! Polynomially weighted approximation of the logarithmic jets by the endpoint chart. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Squeeze

variable {q ε δ L : ℝ} {g : ℝ → ℝ}

private theorem increment (h : Box δ L (fun z => squeeze q z.1 g z.2))
    {a : ℝ} (ha : |a| < δ) (j : ℕ) :
    iteratedDeriv j (fun t => transform (squeeze q a g) (Real.exp t) -
      transform g (Real.exp t)) = fun s => jet q g 0 j a s - jet q g 0 j 0 s := by
  have hz : |(0:ℝ)| < δ := by rw [abs_zero]; exact h.width
  induction j with
  | zero =>
    funext s
    rw [iteratedDeriv_zero,jet_zero,jet_zero,squeeze_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext s
    have he (x) (hx : |x| < δ) :
        HasDerivAt (jet q g 0 j x) (jet q g 0 (j+1) x s) s := by
      simpa only [zero_smul,one_smul,zero_add,Function.uncurry] using
        (h.joint 0 j hx s).path rfl (hasDerivAt_const s x) (hasDerivAt_id' s)
    exact ((he a ha).fun_sub (he 0 hz)).deriv

theorem squeeze_approx (q : ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ j : ℕ, j ≤ 2 → ∀ s : ℝ,
      ‖iteratedDeriv j (fun t => transform (squeeze q a g) (Real.exp t) -
        transform g (Real.exp t)) s‖ ≤ ε / (1+Real.exp s)^k := by
  obtain ⟨δ,L,h⟩ := calibration q hg hc
  obtain ⟨C,hC,hu⟩ := table h k 3
  have hr := h.width
  have hn (d : ℝ) (hd : 0 < d) : ∀ᶠ a : ℝ in 𝓝 0, |a| < d :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa only [abs_zero] using hd))
  filter_upwards [hn δ h.width,hn (δ/2) (half_pos hr),hn (ε/C) (div_pos he hC)]
    with a ha hb hx
  intro j hj s
  rw [increment h ha]
  let I := Icc (-(δ/2)) (δ/2)
  have hm (u) (hu' : u ∈ I) :
      HasDerivWithinAt (fun t => jet q g 0 j t s) (jet q g 1 j u s) I u := by
    have hd := (h.joint 0 j ((abs_le.mpr hu').trans_lt (half_lt_self hr)) s).path rfl
      (hasDerivAt_id' u) (hasDerivAt_const u s)
    simpa only [one_smul,zero_smul,add_zero,Function.uncurry] using hd.hasDerivWithinAt (s := I)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hm
    (fun u hu' => hu 1 j (by omega) u (abs_le.mpr hu') s)
    (convex_Icc _ _) (x := 0) (y := a) (by dsimp [I]; constructor <;> linarith)
    (abs_le.mp hb.le)
  rw [sub_zero,Real.norm_eq_abs,div_mul_eq_mul_div] at hh
  exact hh.trans (div_le_div_of_nonneg_right ((lt_div_iff₀' hC).mp hx).le (by positivity))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

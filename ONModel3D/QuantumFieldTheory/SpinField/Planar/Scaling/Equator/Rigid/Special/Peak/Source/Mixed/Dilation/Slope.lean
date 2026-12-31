module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.ApproxPhysical
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer the infinitesimal dilation to the central scalar using
its measured readings on all positive planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Dilation

open Filter Radial Radial.Forecast
open Selection.Threshold (Fiber)
open Selection.Network.Eliminate.Origin.Cap.Traction (Mark)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Geometry.Wedge (Motion Flow)
open Peak.Wall.Width (Reading output)
open Real (exp log)
open scoped Topology InnerProductSpace

variable {u : Ultrafilter ℕ} {P : Fiber}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Radial.Forecast.Experiment u P H) {R s : ℝ} {x w : H} {U : ℝ → Motion H}

theorem move_label (hx : Label E.C E.N E.j E.J E.l E.p E.X 3 x)
    (hR : 32*E.b ≤ R) (hs : R < s) (hw : Reading E.C E.N E.j E.X R w) :
    ∀ᶠ t : ℝ in 𝓝 0,
      E.l t (E.p (s-R) w) = (exp t)^3 • E.p (exp t*s-R) w := by
  have hp := E.positive
  have hs' : 0 < s := by linarith only [hp,hR,hs]
  have he {d : ℝ} (hd : R ≤ d) :
      E.p (d-R) w = output E.J E.l E.p d ((d^3)⁻¹ • x) :=
    (E.planes.unique_later E.positive E.ratio E.setup.positive E.setup.priced hR hw hd).unique
      (hx.read _ (by linarith only [hp,hR,hd])) E.planes.top (by linarith only [hp,hR,hd])
  have ht : Tendsto (fun t => exp t * s) (𝓝 0) (𝓝 s) := by
    simpa only [Real.exp_zero,one_mul] using (Real.continuous_exp.tendsto 0).mul_const s
  filter_upwards [ht.eventually_const_le hs] with t ht'
  rw [he hs.le,he ht']
  have hv := output_dilate E.J E.l E.p (Real.exp_pos t) (half_pos hs') x
  rwa [Real.log_exp,show 2*(s/2) = s by ring,
    show 2*(exp t*(s/2)) = exp t*s by ring] at hv

theorem slope (hc : Clock U E.p) (h : Label E.C E.N E.j E.J E.l E.p E.X 3 x)
    (hR : 32*E.b ≤ R) (hs : R < s) (hw : Reading E.C E.N E.j E.X R w)
    {y : H} (hy : y ∈ Radial.orbit U) (hd : DifferentiableAt ℝ (fun t => E.l t y) 0) :
    (⟪w,E.p (s-R) (s • energy U y - deriv (fun t => E.l t y) 0)⟫_ℂ).re =
      3 * (⟪w,E.p (s-R) y⟫_ℂ).re := by
  have hp := sub_pos.mpr hs
  have h₁ : HasDerivAt (fun t : ℝ => E.l (-t) y)
      (-deriv (fun t => E.l t y) 0) 0 := by
    simpa only [neg_one_smul] using!
      hd.hasDerivAt.scomp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (neg_zero.symm)
  have h₂ : HasDerivAt (fun t => exp t * s - R) s 0 := by
    simpa using ((Real.hasDerivAt_exp 0).mul_const s).sub_const R
  have h₃ := (hc.derivative _ hp _ hy).scomp_of_eq 0 h₂ (by simp)
  have h₄ : HasDerivAt (fun t => exp t ^ 3) 3 0 := by
    simpa using! (Real.hasDerivAt_exp 0).pow 3
  have h₅ := (hasDerivAt_const (0:ℝ) (E.p (s-R) w)).inner ℂ h₁
  have h₆ := h₄.smul ((hasDerivAt_const (0:ℝ) w).inner ℂ h₃)
  have h₇ := h₅.unique (h₆.congr_of_eventuallyEq (by
    filter_upwards [move_label E h hR hs hw, h₂.continuousAt.tendsto.eventually_const_le
      (by simpa using hp : 0 < exp 0 * s - R)] with t ht hpos
    change ⟪E.p (s-R) w,E.l (-t) y⟫_ℂ = (exp t)^3 • ⟪w,E.p (exp t*s-R) y⟫_ℂ
    rw [← (E.l t).inner_map_map, Heats.dilate_add,add_neg_cancel,E.l.zero,ht,
      ← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,E.heats.symmetric _ hpos]
    rfl))
  simp only [Function.comp_apply,inner_zero_left,add_zero,Real.exp_zero,one_mul,one_pow,one_smul,
    ← E.heats.symmetric _ hp.le,map_neg,inner_neg_right,← Complex.coe_smul,inner_smul_right,
    smul_eq_mul] at h₇
  rw [map_sub,ContinuousLinearMap.map_smul_of_tower,inner_sub_right,← Complex.coe_smul,
    inner_smul_right]
  have h₈ := congrArg Complex.re h₇
  simp only [Complex.sub_re,Complex.add_re,Complex.neg_re,Complex.re_ofReal_mul] at h₈ ⊢
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Dilation
end

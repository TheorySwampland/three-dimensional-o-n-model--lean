module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Angle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! Pairing the affine generator against one point coefficient gives
the baseline with the same three numbers for every pair of tips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle

open MeasureTheory Critical QFTInfra.Foundation Set
open UniqueCFT.Diamond (realTimeVariation realTimeVector minkowski)
open Projection.Axis (baseline)

def first (k : Point 2 → ℂ) (g : Point 2 → ℝ) :=
  (∫ x, (g x : ℂ) * k x).im

variable {k : Point 2 → ℂ} {F : RealTest}

private theorem weighted_integrable (hk : Continuous k) (hF : HasCompactSupport ⇑F)
    {g : Point 2 → ℝ} (hg : Continuous g) (h0 : ∀ x ∉ tsupport ⇑F, g x = 0) :
    Integrable (fun x => (g x : ℂ) * k x) := by
  have hc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hF
    (fun x hx => by by_contra h; exact hx (h0 x h))
  exact ((Complex.continuous_ofReal.comp hg).mul hk).integrable_of_hasCompactSupport
    (hc.comp_left (g := Complex.ofReal) rfl).mul_right

theorem split (hk : Continuous k) (hF : HasCompactSupport ⇑F) (Δ a b : ℝ) :
    first k (generator Δ a b F) = baseline (first k (translation F))
      (first k (dilation Δ F)) (first k (special Δ F)) a b := by
  have hd : Continuous (fderiv ℝ F) := F.smooth'.continuous_fderiv (by simp)
  have he : Integrable (fun x => (translation F x : ℂ) * k x) :=
    weighted_integrable (g := translation F) hk hF (hd.clm_apply continuous_const).neg (fun _ hx => by
      simp [translation,fderiv_of_notMem_tsupport ℝ hx])
  have hb : Integrable (fun x => (dilation Δ F x : ℂ) * k x) :=
    weighted_integrable (g := dilation Δ F) hk hF
      ((hd.clm_apply continuous_id).neg.sub (continuous_const.mul F.continuous))
      (fun _ hx => by simp [dilation,fderiv_of_notMem_tsupport ℝ hx,
        image_eq_zero_of_notMem_tsupport hx])
  have hv : Continuous realTimeVector := by unfold realTimeVector minkowski; fun_prop
  have hc : Integrable (fun x => (special Δ F x : ℂ) * k x) :=
    weighted_integrable (g := special Δ F) hk hF
      (continuous_const.mul ((hd.clm_apply hv).neg.add
        ((continuous_const.mul (continuous_apply 0)).mul F.continuous)))
      (fun _ hx => by simp [special,realTimeVariation,fderiv_of_notMem_tsupport ℝ hx,
        image_eq_zero_of_notMem_tsupport hx])
  have hsplit (x : Point 2) :
      (generator Δ a b F x : ℂ) * k x =
        (((a*b : ℝ) : ℂ) * (translation F x * k x) +
          (((b-a : ℝ) : ℂ) * (dilation Δ F x * k x)) - special Δ F x * k x) /
          ((a+b : ℝ) : ℂ) := by
    rw [generator]
    push_cast
    ring
  have hi : Integrable (fun x => (((a*b : ℝ) : ℂ) * (translation F x * k x) +
      (((b-a : ℝ) : ℂ) * (dilation Δ F x * k x)))) :=
    (he.const_mul (((a*b:ℝ):ℂ))).add (hb.const_mul (((b-a:ℝ):ℂ)))
  rw [first,integral_congr_ae (.of_forall hsplit),integral_div,
    integral_sub hi hc,
    integral_add (he.const_mul _) (hb.const_mul _),integral_const_mul,integral_const_mul]
  simp only [first,baseline,div_eq_mul_inv,← Complex.ofReal_inv,Complex.sub_im,
    Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_mul,
    zero_add,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integration of the Newton jet

The zeroth moment is independent of direction. The linear and quadratic
moments supply the two more singular terms on a ray.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole

open MeasureTheory

variable {g : Space → ℝ} {r : ℝ} {x y : Space}

def mono (g : Space → ℝ) : ℝ := ∫ x, g x

def dip (g : Space → ℝ) (y : Space) : ℝ := ∫ x, g x * ⟪x,y⟫_ℝ

def second (x y : Space) := (3*⟪x,y⟫_ℝ^2-‖x‖^2)/2

def quad (g : Space → ℝ) (y : Space) : ℝ := ∫ x, g x * second x y

theorem jet_radial (hr : 0 < r) (hy : ‖y‖ = 1) (x : Space) :
    r^3 * jet x (r • y) = Poly 1 ⟪x,y⟫_ℝ (second x y) r := by
  rw [jet,Poly,second,norm_smul,hy,mul_one,Real.norm_eq_abs,abs_of_pos hr,
    real_inner_smul_right]
  field_simp

theorem continuous_jet (y : Space) : Continuous (fun x => jet x y) := by
  unfold jet
  fun_prop

theorem integral_jet (hg : Continuous g) (hc : HasCompactSupport g)
    (hr : 0 < r) (hy : ‖y‖ = 1) :
    r^3 * (∫ x, g x * jet x (r • y)) =
      Poly (mono g) (dip g y) (quad g y) r := by
  have h₀ : Integrable g := hg.integrable_of_hasCompactSupport hc
  have h₁ : Integrable (fun x => g x * ⟪x,y⟫_ℝ) :=
    (hg.mul (continuous_id.inner continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have h₂ : Integrable (fun x => g x * second x y) :=
    (hg.mul (by unfold second; fun_prop : Continuous (fun x => second x y))).integrable_of_hasCompactSupport
      hc.mul_right
  have hs : Integrable (fun x => g x*r^2 + g x * ⟪x,y⟫_ℝ*r) :=
    (h₀.mul_const (r^2)).add (h₁.mul_const r)
  rw [← integral_const_mul,Poly,mono,dip,quad,← integral_mul_const,← integral_mul_const,
    ← integral_add (h₀.mul_const (r^2)) (h₁.mul_const r),
    ← integral_add hs h₂]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [mul_left_comm,jet_radial hr hy,Poly]
  ring

theorem jet_error (hg : Continuous g) (hc : HasCompactSupport g)
    (hy : y ≠ 0) (hz : ∀ᶠ x in 𝓝 y, g x = 0)
    (hs : ∀ x, ‖y‖/2 < ‖x‖ → g x = 0) :
    |field g y - ∫ x, g x * jet x y| ≤ 4/‖y‖^4 * moment g := by
  have hk := integrable_kernel hg hc hz
  have hj : Integrable (fun x => g x * jet x y) := (hg.mul (continuous_jet y)).integrable_of_hasCompactSupport hc.mul_right
  have hm := (integrable_moment hg hc).const_mul (4/‖y‖^4)
  rw [field,← integral_sub hk hj,moment,← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (hk.sub hj).abs hm ?_)
  intro x
  change |g x * ‖x-y‖⁻¹ - g x * jet x y| ≤ (4/‖y‖^4) * (|g x| * ‖x‖^3)
  rw [← mul_sub,abs_mul,mul_left_comm (4/‖y‖^4)]
  rcases le_or_gt ‖x‖ (‖y‖/2) with hx|hx
  · exact mul_le_mul_of_nonneg_left (jet_bound hy hx) (abs_nonneg _)
  simp [hs x hx]

theorem Source.jet_limit {u : ℝ → Space → ℝ} (hs : Source u) (hy : y ≠ 0)
    {a : ℝ} (h : Tendsto (fun r => field (u r) y) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun r => ∫ x, u r x * jet x y) (𝓝[>] 0) (𝓝 a) := by
  have hd : Tendsto (fun r => field (u r) y - ∫ x, u r x * jet x y)
      (𝓝[>] 0) (𝓝 0) := by
    have ht := hs.decay.const_mul (4/‖y‖^4)
    rw [mul_zero] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hs.cont,hs.compact,hs.outside,hs.away hy,
      Ioo_mem_nhdsGT (by positivity : 0 < ‖y‖/4)] with r h₁ h₂ h₃ h₄ h₅
    rw [Real.norm_eq_abs]
    exact jet_error h₁ h₂ hy h₄ fun x hx => h₃ x (by linarith [h₅.2])
  simpa only [sub_sub_cancel,sub_zero] using h.sub hd

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end

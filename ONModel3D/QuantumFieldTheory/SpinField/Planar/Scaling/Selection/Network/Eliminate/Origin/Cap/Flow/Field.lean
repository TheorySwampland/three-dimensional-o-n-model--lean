module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Shear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The velocity of the exterior table is cut off inside the shell and
made constant near every stored slot. In the original coordinates it is
a blended field with a Lipschitz constant of order `1/ρ`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow

open Thermal.Exclusion.Delete.Exterior
open Thermal.Exclusion.Delete.Exterior.Shell
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready total inverse chart agreement velocity_smooth)
open Stress.WardFlux (specialField special_smooth)
open QFTInfra.Foundation Filter
open scoped Classical Topology ContDiff

variable {S : Finset (Point 2)} {x y z : Point 2} {ρ t : ℝ}

/-- The cut velocity at the present position of the point `y`. -/
def drift (ρ t : ℝ) (y : Point 2) : Point 2 := base y • velocity ρ (total (t*ρ⁻¹) y)

/-- The same velocity on physical space, constant near the slots. -/
def rigid (S : Finset (Point 2)) (ρ t : ℝ) : Point 2 → Point 2 :=
  blend S (drift ρ t) ∘ inverse (t*ρ⁻¹)

theorem drift_smooth (h : Ready ρ t) : ContDiff ℝ ∞ (drift ρ t) :=
  base_smooth.smul ((velocity_smooth ρ).comp h.close.smooth)

theorem rigid_smooth (h : Ready ρ t) (S : Finset (Point 2)) : ContDiff ℝ ∞ (rigid S ρ t) :=
  (blend_smooth S (drift_smooth h)).comp h.close.inverse_smooth

theorem rigid_pull (h : Ready ρ t) (S : Finset (Point 2)) :
    rigid S ρ t ∘ total (t*ρ⁻¹) = blend S (drift ρ t) := by
  funext y
  exact congrArg (blend S (drift ρ t)) (h.close.left y)

theorem rigid_eventually (h : Ready ρ t) {v : Point 2 → Point 2}
    (hv : blend S (drift ρ t) =ᶠ[𝓝 y] v ∘ total (t*ρ⁻¹)) :
    rigid S ρ t =ᶠ[𝓝 (total (t*ρ⁻¹) y)] v := by
  have ht : Tendsto (inverse (t*ρ⁻¹)) (𝓝 (total (t*ρ⁻¹) y)) (𝓝 y) := by
    have := (h.close.inverse_smooth.continuous).tendsto (total (t*ρ⁻¹) y)
    rwa [h.close.left] at this
  filter_upwards [ht.eventually hv] with z hz
  change blend S (drift ρ t) (inverse _ z) = v z
  rw [hz,Function.comp_apply,h.close.right]

/-- A stored slot moves by translation, together with a neighborhood. -/
theorem rigid_site (h : Ready ρ t) (hx : x ∈ S) (hr : x ∈ region (Point 2)) :
    rigid S ρ t =ᶠ[𝓝 (chart ρ t x)] fun _ => base x • velocity ρ (chart ρ t x) := by
  rw [← (agreement hr ρ t).self_of_nhds]
  exact rigid_eventually h (blend_site hx)

theorem total_origin (s : ℝ) : total s 0 = 0 := by
  have hp : Flow.parameter s 0 = 0 := by
    rw [Flow.parameter,base_inner (by simp),mul_zero,zero_mul]
  rw [total,Flow.change,hp,Stress.WardFlux.Chart.move_zero]

theorem total_norm (h : Ready ρ t) (y : Point 2) :
    7/8*‖y‖ ≤ ‖total (t*ρ⁻¹) y‖ ∧ ‖total (t*ρ⁻¹) y‖ ≤ 9/8*‖y‖ := by
  have := h.close.distortion y 0
  rwa [total_origin,dist_zero_right,dist_zero_right] at this

/-- The Lipschitz constant is of order `1/ρ` on a ball which contains
the whole shell. -/
theorem drift_lipschitz :
    ∃ B > (0:ℝ), ∀ ρ > (0:ℝ), ∀ t : ℝ, Ready ρ t →
      ∀ y ∈ Metric.ball (0:Point 2) 78, ∀ z ∈ Metric.ball (0:Point 2) 78,
        ‖drift ρ t y - drift ρ t z‖ ≤ (B/ρ) * dist y z := by
  obtain ⟨A,hA⟩ := control (Point 2)
  let K := Metric.closedBall (0:Point 2) 90
  have hs : ContDiff ℝ ∞ (fun x : Point 2 => specialField x 2) := special_smooth 2
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:Point 2) 90).exists_bound_of_continuousOn
    hs.continuous.continuousOn
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:Point 2) 90).exists_bound_of_continuousOn
    (hs.continuous_fderiv (by simp)).continuousOn
  have h₀ : (0:Point 2) ∈ K := Metric.mem_closedBall_self (by norm_num)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0 h₀)
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0 h₀)
  have hA₀ := hA.nonneg
  refine ⟨A*D+2*(L*(9/8))+1,by positivity,fun ρ hρ t h y hy z hz => ?_⟩
  let T := total (t*ρ⁻¹)
  have hin (w : Point 2) (hw : w ∈ Metric.ball (0:Point 2) 78) : T w ∈ K := by
    rw [Metric.mem_ball,dist_zero_right] at hw
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (total_norm h w).2.trans (by linarith only [hw])
  have hlip : ‖specialField (T y) 2 - specialField (T z) 2‖ ≤ L * (9/8*dist y z) := by
    refine ((convex_closedBall (0:Point 2) 90).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hs.differentiable (by simp) w) (fun w hw => hL w hw)
      (hin z hz) (hin y hy)).trans (mul_le_mul_of_nonneg_left ?_ hL₀)
    rw [← dist_eq_norm]
    exact (h.close.distortion y z).2
  have hb : |base z| ≤ 2 := by
    have h₁ := (inner (Point 2)).nonneg (x := z)
    have h₂ := (inner (Point 2)).le_one (x := z)
    unfold base
    exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  have he : drift ρ t y - drift ρ t z = ρ⁻¹ • ((base y-base z) • specialField (T y) 2 +
      base z • (specialField (T y) 2 - specialField (T z) 2)) := by
    simp only [drift,velocity,T]
    module
  rw [he,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hρ).le]
  have hn : ‖(base y-base z) • specialField (T y) 2 +
      base z • (specialField (T y) 2 - specialField (T z) 2)‖ ≤
        (A*D+2*(L*(9/8))+1) * dist y z := by
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    refine (add_le_add (mul_le_mul (hA.base y z) (hD _ (hin y hy)) (norm_nonneg _)
      (mul_nonneg hA₀ dist_nonneg)) (mul_le_mul hb hlip (norm_nonneg _) zero_le_two)).trans ?_
    nlinarith only [dist_nonneg (x := y) (y := z)]
  exact (mul_le_mul_of_nonneg_left hn (inv_pos.mpr hρ).le).trans_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow
end

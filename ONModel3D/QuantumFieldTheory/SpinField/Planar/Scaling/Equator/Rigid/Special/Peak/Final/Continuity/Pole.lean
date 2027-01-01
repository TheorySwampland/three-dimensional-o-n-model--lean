module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Active
import Mathlib.Tactic.Positivity

/-! As the geometric parameters move the transported
sensor is continuous even at the missing pole. The test vanishes
there and in a neighbourhood of that pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity

open Real Set Filter
open Equator.Quiet.Profile.Insertion (kernel kernel_smooth kernel_zero)
open Equator.Quiet.Sphere (smooth_radius)
open QFTInfra.Foundation (Point radius)
open Source (quadratic)
open Source.Motion (path denominator denominator_nonneg quadratic_norm quadratic_path quadratic_dot)
open scoped Topology

variable {A : Type*} [TopologicalSpace A] {q v : A → Point 2} {u : A → ℝ} {h : ℝ}

theorem at_pole (hq : Continuous q) (hv : Continuous v) (hu : Continuous u)
    (hh : 0 < h) (he : ∀ a, h ≤ ‖q a‖) {a : A}
    (hz : denominator (q a) (v a) (u a) = 0) :
    (fun a => kernel h (path (q a) (v a) (u a) - q a)) =ᶠ[𝓝 a] fun _ => 0 := by
  have hd : Continuous (fun a => denominator (q a) (v a) (u a)) := by
    simp only [denominator,quadratic_dot,dotProduct]
    fun_prop
  have ha : Continuous (fun x : Point 2 => Source.quadratic x) := smooth_radius.continuous.div_const (4 : ℝ)
  have hc := ha.comp hv
  have hy : v a ≠ 0 := by
    intro h
    simp [h,denominator,quadratic_dot] at hz
  have hp : 0 < Source.quadratic (v a) :=
    div_pos (pow_pos (Stress.Geometry.radius_pos hy) 2) (by norm_num)
  have hb : Continuous (fun a => (‖q a‖+h)^2 * denominator (q a) (v a) (u a)) :=
    ((hq.norm.add continuous_const).pow 2).mul hd
  have hl : ∀ᶠ b in 𝓝 a, (‖q b‖+h)^2 * denominator (q b) (v b) (u b) < Source.quadratic (v b) :=
    hb.continuousAt.eventually_lt hc.continuousAt (by simpa only [hz,mul_zero] using hp)
  filter_upwards [hl] with b hb
  apply kernel_zero hh
  rcases (denominator_nonneg (q b) (v b) (u b)).eq_or_lt with ht|ht
  · rw [path,← ht,inv_zero,zero_smul,zero_sub,norm_neg]
    exact he b
  by_contra! hn
  have hd' : ‖path (q b) (v b) (u b)‖ ≤ ‖q b‖ + h :=
    (norm_le_norm_add_norm_sub (q b) _).trans (add_le_add le_rfl (by rw [norm_sub_rev]; exact hn.le))
  have hh' := (quadratic_norm _).trans (pow_le_pow_left₀ (norm_nonneg _) hd' 2)
  rw [quadratic_path,div_le_iff₀ ht] at hh'
  exact hb.not_ge hh'

theorem transported (hq : Continuous q) (hv : Continuous v) (hu : Continuous u)
    (hh : 0 < h) (he : ∀ a, h ≤ ‖q a‖) :
    Continuous (fun a => kernel h (path (q a) (v a) (u a) - q a)) := by
  have hd : Continuous (fun a => denominator (q a) (v a) (u a)) := by
    simp only [denominator,quadratic_dot,dotProduct]
    fun_prop
  have ha : Continuous (fun x : Point 2 => Source.quadratic x) := smooth_radius.continuous.div_const (4 : ℝ)
  have hc := ha.comp hv
  rw [continuous_iff_continuousAt]
  intro a
  by_cases hz : denominator (q a) (v a) (u a) = 0
  · exact (at_pole hq hv hu hh he hz).continuousAt
  have hl : Continuous (fun a => v a + (u a * Source.quadratic (v a)) • q a) :=
    hv.add ((hu.mul hc).smul hq)
  exact ((kernel_smooth h).continuous.continuousAt).comp
    (((hd.continuousAt.inv₀ hz).smul hl.continuousAt).sub hq.continuousAt)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity
end

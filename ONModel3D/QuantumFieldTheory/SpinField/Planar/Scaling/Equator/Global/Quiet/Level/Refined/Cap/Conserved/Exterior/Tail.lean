module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Exterior.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A remote shell at scale R has a uniform fourth-power bound on all the required primary components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Exterior

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale reflected_scale reflected_word reflected_size)
open Stress.WardFlux
open Stress.WardFlux.Single
open Stress.Visible.Spin (Family)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ward.Spin (frame)
open Flux (read formula Slice kernel move)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d r t : ℝ} {n : ℕ} {x : Point 2} {y : Config 2 n}
    (s : System Q Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)
local notation "P₀" => Primary G₀ Δ d


theorem outer_shell {u : Point 2} (hu : u ∈ transition) (hr : 16 ≤ r) :
    r/16 ≤ radius (r • u) ∧ 1 ≤ radius (r • u) := by
  have hr' : 0 < r := by linarith
  have h := mul_le_mul_of_nonneg_left (transition_width hu).1 hr'.le
  rw [radius_smul hr'.le]
  constructor <;> linarith only [h,hr]

theorem shell_eventually {P : Point 2 → Prop} (h : ∀ᶠ u in 𝓝 (0:Point 2), P u) :
    ∀ᶠ r : ℝ in atTop, ∀ u ∈ transition, P (inversion (r • u)) := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [eventually_ge_atTop (16:ℝ),eventually_gt_atTop (16/δ)] with r hr hr'
  intro u hu
  obtain ⟨ha,he⟩ := outer_shell hu hr
  have hn : r • u ≠ 0 := smul_ne_zero (by linarith : r ≠ 0) (transition_inside hu).1
  apply hb
  rw [Metric.mem_ball,dist_zero_right]
  apply lt_of_le_of_lt (Scaling.Collision.norm_le_radius _)
  rw [interaction_radius,inv_radius hn,inv_lt_iff_one_lt_mul₀ (radius_pos hn)]
  have hp := mul_le_mul_of_nonneg_right ha hδ.le
  linarith only [(div_lt_iff₀ hδ).mp hr',hp,mul_comm δ (radius (r • u))]

include s in
theorem fourth (hd : 2 ≤ d) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hn : ∀ i, y i ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ u ∈ transition, ∀ v : P₀,
      r^4 * |Flux.read G₀ Δ d l (r • u) y v.val| ≤ C * ‖v.val‖ := by
  obtain ⟨C,hC,hb⟩ := remote_bound s d l hy hn
  refine ⟨16^4*C,by positivity,?_⟩
  filter_upwards [shell_eventually hb,eventually_ge_atTop (16:ℝ)] with r h hr
  intro u hu v
  have hq := h u hu (inv_ne (smul_ne_zero (by linarith : r ≠ 0) (transition_inside hu).1)) v
  rw [inv_twice] at hq
  obtain ⟨ha,he⟩ := outer_shell hu hr
  have hp : (r/16)^4 ≤ radius (r • u)^(2*d) := by
    apply (pow_le_pow_left₀ (by linarith : 0 ≤ r/16) ha 4).trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le he (by norm_num; linarith only [hd])
  have ht := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans hq) (by norm_num : (0:ℝ) ≤ 16^4)
  rw [← mul_assoc,← mul_assoc,← mul_pow,mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0)] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Exterior
end

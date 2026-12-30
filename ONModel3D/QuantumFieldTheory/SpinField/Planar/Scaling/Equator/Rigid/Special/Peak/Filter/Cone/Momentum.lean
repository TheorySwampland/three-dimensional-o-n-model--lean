module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Plane
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The difference of the two physical null generators acts on
a plane output by the raising block, divided by the height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable [CompleteSpace H] {d e : ℝ}
local notation "T" => unitRadial J l p

variable {A B : ℝ → H →L[ℂ] H} {K : H →L[ℂ] H}

open Ray (bend)
open Equator.Peak.Wall.Width (output)

omit [CompleteSpace H] in
theorem ScaledBy.transport (h : ScaledBy l A) (hx : x ∈ domain A) (s : ℝ) :
    l s x ∈ domain A ∧ generator A (l s x) = exp (-s) • l s (generator A x) := by
  have h₁ := (rate_generator hx).rescale (Real.exp_pos (-s))
  unfold Rate at h₁
  have h₂ : Rate A (l s x) (-(exp (-s) • l s (generator A x))) := by
    unfold Rate
    have hc := ((l s).continuous.tendsto _).comp h₁
    rw [← Complex.coe_smul (exp (-s)),map_smul,map_neg,Complex.coe_smul,smul_neg] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Function.comp_apply,← Complex.coe_smul,map_smul,map_sub,
      h _ _ (mul_pos (Real.exp_pos _) ht),← mul_assoc,← Real.exp_add,add_neg_cancel,
      Real.exp_zero,one_mul,Complex.coe_smul]
  exact ⟨h₂.mem,by rw [h₂.generator_eq,neg_neg]⟩

omit [CompleteSpace H] in
theorem output_scale (ha : 0 < a) (x : H) :
    output J l p a x = l (log a) (bend J l p 1 x) := by
  rw [output, Ray.bend_apply, Heats.dilate_add, ← Real.log_mul ha.ne' (by positivity),
    one_add_one_eq_two,mul_comm a]

namespace Direction

variable (h : Direction J l p A B)
include h

theorem drive_up (hx : x ∈ core T) :
    bracket (drive J l p) (upward J p A B) x =
      angular J A B x + angular J A B x - upward J p A B x :=
  core_eval h.relations.evolution_up hx

theorem drive_down (hx : x ∈ core T) :
    bracket (drive J l p) (downward J p A B) x = downward J p A B x :=
  core_eval h.relations.evolution_down hx

theorem drive_angle (hx : x ∈ core T) :
    bracket (drive J l p) (angular J A B) x = downward J p A B x :=
  core_eval h.relations.evolution_turn hx

theorem bend_up (hx : x ∈ core T) :
    bend J l p 1 (upward J p A B x) =
      generator A (bend J l p 1 x) - generator B (bend J l p 1 x) := by
  let U := upward J p A B
  let V := downward J p A B
  let M := angular J A B
  let R := U - M - M + V
  let S := M - V
  have hr : ∀ z ∈ core T, R z ∈ core T := by
    intro z hz
    exact (core T).add_mem ((core T).sub_mem
      ((core T).sub_mem (h.up_core hz) (h.angular_core hz)) (h.angular_core hz)) (h.down_core hz)
  have hs : ∀ z ∈ core T, S z ∈ core T := fun _ hz =>
    (core T).sub_mem (h.angular_core hz) (h.down_core hz)
  have h₁ := weight_bend h.heats h.levels R (-1) hr (fun z hz => by
    have hu := h.drive_up hz
    have hv := h.drive_down hz
    have hm := h.drive_angle hz
    rw [bracket_apply,sub_eq_iff_eq_add] at hu hv hm
    simp only [bracket_apply,R,U,V,M,LinearMap.add_apply,LinearMap.sub_apply,
      map_add,map_sub,hu,hv,hm]
    module) hx (zero_le_one : (0:ℝ) ≤ 1)
  have h₂ := weight_bend h.heats h.levels S 0 hs (fun z hz => by
    have hv := h.drive_down hz
    have hm := h.drive_angle hz
    rw [bracket_apply,sub_eq_iff_eq_add] at hv hm
    simp only [bracket_apply,S,V,M,LinearMap.sub_apply,map_sub,hv,hm]
    module) hx (zero_le_one : (0:ℝ) ≤ 1)
  have h₃ := weight_bend h.heats h.levels V 1 (fun _ hz => h.down_core hz)
    (fun _ hz => by rw [one_smul]; exact h.drive_down hz) hx (zero_le_one : (0:ℝ) ≤ 1)
  rw [Real.rpow_neg (by positivity),Real.rpow_one,one_add_one_eq_two] at h₁
  rw [Real.rpow_zero,one_smul] at h₂
  rw [Real.rpow_one,one_add_one_eq_two] at h₃
  have he : upward J p A B x = R x + S x + S x + V x := by
    simp only [U,V,M,R,S,LinearMap.add_apply,LinearMap.sub_apply]
    abel
  rw [he,map_add,map_add,map_add,h₁,h₂,h₃,← field_sum (J := J)]
  simp only [U,V,M,R,S,upward,downward,LinearMap.add_apply,LinearMap.sub_apply]
  module

theorem output_domain (hx : x ∈ core T) (ha : 0 < a) : output J l p a x ∈ domain A := by
  rw [output_scale ha]
  exact (h.up.transport (h.common_core (bend_core h.heats h.levels hx zero_le_one)).1 _).1

theorem momentum (hx : x ∈ core T) (ha : 0 < a) :
    generator A (output J l p a x) - generator B (output J l p a x) =
      a⁻¹ • output J l p a (upward J p A B x) := by
  have hy := bend_core h.heats h.levels hx (zero_le_one : (0:ℝ) ≤ 1)
  rw [output_scale ha,output_scale ha,(h.up.transport (h.common_core hy).1 _).2,
    (h.down.transport (h.swap.common_core hy).1 _).2,Real.exp_neg,Real.exp_log ha,
    ← smul_sub,← map_sub,← h.bend_up hx]

end Direction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end

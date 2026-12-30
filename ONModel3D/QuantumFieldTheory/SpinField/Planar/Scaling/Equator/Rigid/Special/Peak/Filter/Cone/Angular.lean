module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Cross
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The angular operator preserves every radial layer. Its
dilation commutator recovers the other spatial component and puts
that component on the finite energy domain. -/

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

namespace Direction

variable (h : Direction J l p A B)
include h

theorem angular_layer (hx : x ∈ layer T d) : angular J A B x ∈ layer T d := by
  refine h.levels.mem_layer_of_others fun e he => ?_
  have hz (z : H) (hze : z ∈ layer T e) : ⟪z,angular J A B x⟫_ℂ = 0 := by
    have hx' := layer_core hx
    have hz' := layer_core hze
    have hmd : ⟪angular J A B z,energy J p x⟫_ℂ =
        ⟪energy J p z,angular J A B x⟫_ℂ := by
      rw [h.energy_sum hx',h.energy_sum hz']
      simp only [angular,LinearMap.sub_apply,inner_add_left,inner_add_right,
        inner_sub_left,inner_sub_right,(h.cross hz' hx').1]
      abel
    rw [energy_apply h.heats h.levels hx,energy_apply h.heats h.levels hze,
      inner_smul_left_eq_smul,inner_smul_right_eq_smul,← h.angular_pair hz' hx'] at hmd
    by_contra hn
    exact he (smul_left_injective ℝ hn hmd.symm)
  rw [← inner_self_eq_zero (𝕜 := ℂ),inner_part (part_mem T e _)]
  exact hz _ (part_mem T e _)

theorem angular_core (hx : x ∈ core T) : angular J A B x ∈ core T :=
  core_map _ (fun _ _ hz => layer_core (h.angular_layer hz)) hx

theorem angular_energy (hx : x ∈ core T) :
    bracket (angular J A B) (energy J p) x = 0 := by
  have H : bracket (angular J A B) (energy J p) x = (0 : Module.End ℂ H) x := by
    refine core_eq _ _ (fun _ _ hz => ?_) hx
    rw [bracket_apply,energy_apply h.heats h.levels hz,energy_apply h.heats h.levels
      (h.angular_layer hz),LinearMap.map_smul_of_tower,sub_self,LinearMap.zero_apply]
  exact H

private theorem forms (hx : x ∈ core T) (hy : y ∈ core T) :
    ⟪dilate l y,energy J A x⟫_ℂ + ⟪energy J A y,dilate l x⟫_ℂ = -⟪edge J A y,x⟫_ℂ ∧
    ⟪dilate l y,edge J A x⟫_ℂ + ⟪edge J A y,dilate l x⟫_ℂ = -⟪energy J A y,x⟫_ℂ := by
  have hr := (dilate_rate h.heats h.levels hx).1
  have hl := (dilate_rate h.heats h.levels hy).2
  have h₁ := scale_form h.factor.first (h.common_core hx).1 (h.common_core hy).1 hr hl
    (f := fun t => 1+t) (by simp) ((hasDerivAt_id' (0:ℝ)).const_add 1)
    (fun _ ht => add_pos one_pos ht) (fun _ ht _ hs => h.up.up ht hs x)
  have hv : HasDerivAt (fun t : ℝ => 1/(1+t)) (-1) 0 := by
    refine ((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_div ((hasDerivAt_id' (0:ℝ)).const_add 1)
      (by norm_num)).congr_deriv ?_
    norm_num
  have h₂ := scale_form (h.factor.first.conjugate J)
    (h.common_core hx).2 (h.common_core hy).2 hr hl (by norm_num) hv
    (fun _ ht => by positivity) (fun _ ht _ hs => h.up.down h.heats ht hs x)
  rw [one_smul] at h₁
  rw [neg_smul,one_smul,neg_neg] at h₂
  constructor
  · simp only [energy,edge,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
      inner_smul_left_eq_smul,inner_smul_right_eq_smul,inner_add_left,inner_add_right,
      inner_sub_left]
    rw [← smul_add,add_add_add_comm,h₁,h₂]
    module
  simp only [energy,edge,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    inner_smul_left_eq_smul,inner_smul_right_eq_smul,inner_sub_left,inner_sub_right,
    inner_add_left]
  rw [← smul_add,sub_add_sub_comm,h₁,h₂]
  module

theorem dilate_angular (hx : x ∈ core T) :
    bracket (dilate l) (angular J A B) x = field J A B x := by
  refine core_ext h.levels fun y hy => ?_
  rw [bracket_apply,inner_sub_right,dilate_skew h.heats h.levels hy (h.angular_core hx),
    h.angular_pair hy (dilate_core h.heats h.levels hx), h.field_pair hy hx]
  simp only [angular,field,LinearMap.sub_apply,inner_sub_right,inner_sub_left]
  rw [← neg_neg (⟪edge J A y,x⟫_ℂ), ← neg_neg (⟪edge J B y,x⟫_ℂ),
    ← (h.forms hx hy).1,← (h.swap.forms hx hy).1]
  abel

theorem field_core (hx : x ∈ core T) : field J A B x ∈ core T := by
  rw [← h.dilate_angular hx,bracket_apply]
  exact (core T).sub_mem (dilate_core h.heats h.levels (h.angular_core hx))
    (h.angular_core (dilate_core h.heats h.levels hx))

theorem dilate_field (hx : x ∈ core T) :
    bracket (dilate l) (field J A B) x = angular J A B x := by
  refine core_ext h.levels fun y hy => ?_
  rw [bracket_apply,inner_sub_right,dilate_skew h.heats h.levels hy (h.field_core hx),
    h.field_pair hy (dilate_core h.heats h.levels hx),h.angular_pair hy hx]
  simp only [angular,field,LinearMap.sub_apply,inner_sub_left,inner_sub_right]
  rw [← neg_neg (⟪energy J A y,x⟫_ℂ), ← neg_neg (⟪energy J B y,x⟫_ℂ),
    ← (h.forms hx hy).2,← (h.swap.forms hx hy).2]
  abel

end Direction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end

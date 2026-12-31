module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Bend.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Momentum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! On a homogeneous layer the lowering operator measures the distance
of the bent output from its top energy. Its pairing against the same
output suffices to detect the whole lowering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Thermal.Dose.Transport.Physical (unitRadial Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open WallFilter WallFilter.Cone WallFilter.Ray
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Conjugation H} {l : Flow (Motion H)} {p A B : ℝ → H →L[ℂ] H}
    {x y : H} {d : ℝ}

local notation "T" => unitRadial J l p

variable (hh : Heats J l p) (hs : Levels (unitRadial J l p)) (hp : WallFilter.Cone.Branch p)
include hh hs

theorem bend_fall (hx : x ∈ layer T d) :
    bend J l p 1 (fall J l p x) =
      (2:ℝ) • (d • bend J l p 1 x - energy J p (bend J l p 1 x)) := by
  have hm := layer_core hx
  have hu : bend J l p 1 (drive J l p x) = drive J l p (bend J l p 1 x) := by
    simpa only [Real.rpow_zero,one_smul] using weight_bend hh hs (drive J l p) 0
      (fun _ hz => (Flux.Pole.stable hh hs hz).2.1)
      (fun _ _ => by rw [bracket_apply,sub_self,zero_smul]) hm zero_le_one
  have hv := Flux.Pole.bend_fall hh hs hm
  rw [drive,LinearMap.sub_apply,LinearMap.sub_apply,
    energy_apply hh hs hx,map_sub,ContinuousLinearMap.map_smul_of_tower,hv] at hu
  rw [hv]
  linear_combination (norm := module) (2:ℝ) • hu

attribute [local instance] InnerProductSpace.complexToReal

include hp

theorem energy_gap (hx : x ∈ sublevel T d)
    (he : ⟪d • x - energy J p x,x⟫_ℝ = 0) : x ∈ layer T d := by
  let y := d • x - energy J p x
  have hf (e : ℝ) : ⟪y,part T e x⟫_ℝ = (d-e)*‖part T e x‖^2 := by
    have hv := part_mem T e x
    have hj := hp.energy_pair (core_common hh hs (sublevel_core hx))
      (core_common hh hs (layer_core hv))
    unfold y
    rw [inner_sub_left,real_inner_smul_left,real_inner_eq_re_inner ℂ (energy J p x)]
    rw [← hj,energy_apply hh hs hv,← real_inner_eq_re_inner ℂ,
      real_inner_smul_right,← real_inner_self_eq_norm_sq,real_inner_eq_re_inner ℂ,
      real_inner_eq_re_inner ℂ,part_inner hv,sub_mul]
  have hsum : ∑ e ∈ (hs.finite d).toFinset, (d-e)*‖part T e x‖^2 = 0 := by
    simp_rw [← hf]
    rw [← inner_sum,← hs.sublevel_sum hx]
    exact he
  refine hs.mem_layer_of_others fun e he' => ?_
  by_contra hn
  have hd : e < d := lt_of_le_of_ne (le_of_not_gt fun h' =>
    hn (hs.mem_sublevel.mp hx _ h')) he'
  have hm := (hs.finite d).mem_toFinset.mpr
    (show e ≤ d ∧ layer T e ≠ ⊥ from
      ⟨hd.le,(Submodule.ne_bot_iff _).mpr ⟨_,part_mem T e x,hn⟩⟩)
  have hv := (Finset.sum_eq_zero_iff_of_nonneg fun a ha =>
    mul_nonneg (sub_nonneg.mpr ((hs.finite d).mem_toFinset.mp ha).1)
      (sq_nonneg ‖part T a x‖)).mp hsum e hm
  exact (mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))).ne' hv

theorem self_fall (hx : x ∈ layer T d)
    (hz : (⟪bend J l p 1 (fall J l p x),bend J l p 1 x⟫_ℂ).re = 0) :
    fall J l p x = 0 := by
  rw [bend_fall hh hs hx,← RCLike.re_to_complex,← real_inner_eq_re_inner ℂ,real_inner_smul_left] at hz
  have hv := energy_gap hh hs hp
    (bend_sublevel hh hs (layer_le_sublevel le_rfl hx) zero_le_one)
    ((mul_eq_zero.mp hz).resolve_left two_ne_zero)
  apply bend_injective hh zero_le_one
  rw [bend_fall hh hs hx,energy_apply hh hs hv,sub_self,smul_zero,map_zero]

theorem pure_bend (hx : x ∈ layer T d) (hz : fall J l p x = 0) :
    bend J l p 1 x = (1+1:ℝ)^(-d) • x := by
  have he := bend_fall hh hs hx
  rw [hz,map_zero,eq_comm,smul_eq_zero] at he
  have hv := energy_gap hh hs hp
    (bend_sublevel hh hs (layer_le_sublevel le_rfl hx) zero_le_one)
    (by rw [he.resolve_left two_ne_zero,inner_zero_left])
  exact (part_self hv).symm.trans (bend_part_self hh hs hx zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end

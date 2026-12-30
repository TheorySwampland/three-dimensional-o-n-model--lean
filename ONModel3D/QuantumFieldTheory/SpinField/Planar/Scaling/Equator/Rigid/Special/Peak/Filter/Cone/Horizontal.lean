module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Restriction
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Horizontal momentum components on the full space. Their
raising and lowering grades follow from the time energy, and the
components are adjoint on the common finite core. -/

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

def upward (J : Conjugation H) (p A B : ℝ → H →L[ℂ] H) : Module.End ℂ H :=
  field J A B + bracket (angular J A B) (edge J p)

def downward (J : Conjugation H) (p A B : ℝ → H →L[ℂ] H) : Module.End ℂ H :=
  field J A B - bracket (angular J A B) (edge J p)

omit [CompleteSpace H] in
theorem core_eval {U V : Module.End ℂ (core K)} (he : U = V) (hx : x ∈ core K) :
    (U ⟨x,hx⟩).val = (V ⟨x,hx⟩).val := by rw [he]

namespace Direction

variable (h : Direction J l p A B)
include h

theorem up_core (hx : x ∈ core T) : upward J p A B x ∈ core T :=
  ((h.side + bracket h.angle h.axis) ⟨x,hx⟩).property

theorem down_core (hx : x ∈ core T) : downward J p A B x ∈ core T :=
  ((h.side - bracket h.angle h.axis) ⟨x,hx⟩).property

theorem up_pair (hx : x ∈ core T) (hy : y ∈ core T) :
    ⟪x,upward J p A B y⟫_ℂ = ⟪downward J p A B x,y⟫_ℂ := by
  rw [upward,downward,LinearMap.add_apply,LinearMap.sub_apply,bracket_apply,bracket_apply,
    inner_add_right,inner_sub_right,inner_sub_left,inner_sub_left,h.field_pair hx hy,
    h.angular_pair hx (edge_core h.heats h.levels hy),h.edge_pair hx (h.angular_core hy),
    h.edge_pair (h.angular_core hx) hy,h.angular_pair (edge_core h.heats h.levels hx) hy]
  abel

private theorem layer_of_energy (hx : x ∈ core T) (hd : energy J p x = d • x) :
    x ∈ layer T d := by
  refine h.levels.mem_layer_of_others fun e he => ?_
  have hy := part_mem T e x
  have hv := h.energy_pair (layer_core hy) hx
  rw [hd,energy_apply h.heats h.levels hy,inner_smul_right_eq_smul,
    inner_smul_left_eq_smul] at hv
  rw [← inner_self_eq_zero (𝕜 := ℂ),inner_part hy]
  by_contra hn
  exact he (smul_left_injective ℝ hn hv.symm)

theorem up_layer (hx : x ∈ layer T d) : upward J p A B x ∈ layer T (d+1) := by
  have hx' := layer_core hx
  have he : bracket (energy J p) (upward J p A B) x = upward J p A B x :=
    core_eval h.relations.rises hx'
  rw [bracket_apply,energy_apply h.heats h.levels hx,LinearMap.map_smul_of_tower,
    sub_eq_iff_eq_add] at he
  apply h.layer_of_energy (h.up_core hx')
  rw [he,add_smul,one_smul,add_comm]

theorem down_layer (hx : x ∈ layer T d) : downward J p A B x ∈ layer T (d-1) := by
  have hx' := layer_core hx
  have he : bracket (energy J p) (downward J p A B) x = -downward J p A B x :=
    core_eval h.relations.descends hx'
  rw [bracket_apply,energy_apply h.heats h.levels hx,LinearMap.map_smul_of_tower,
    sub_eq_iff_eq_add] at he
  apply h.layer_of_energy (h.down_core hx')
  rw [he,sub_smul,one_smul,sub_eq_add_neg,add_comm]

theorem up_commute (hx : x ∈ core T) :
    rise J l p (upward J p A B x) = upward J p A B (rise J l p x) := by
  have he := core_eval h.relations.commute hx
  apply sub_eq_zero.mp
  exact he

theorem up_transverse (hx : x ∈ core T) :
    bracket (fall J l p) (upward J p A B) x = (2:ℝ) • angular J A B x := by
  rw [two_smul]
  exact core_eval h.relations.transverse hx

theorem down_transverse (hx : x ∈ core T) :
    bracket (downward J p A B) (rise J l p) x = (2:ℝ) • angular J A B x := by
  rw [two_smul]
  exact core_eval h.relations.transpose hx

theorem horizontal (hx : x ∈ layer T d) :
    bracket (downward J p A B) (upward J p A B) x = (2*d:ℝ) • x := by
  rw [mul_smul,two_smul,← energy_apply h.heats h.levels hx]
  exact core_eval h.relations.horizontal (layer_core hx)

end Direction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end

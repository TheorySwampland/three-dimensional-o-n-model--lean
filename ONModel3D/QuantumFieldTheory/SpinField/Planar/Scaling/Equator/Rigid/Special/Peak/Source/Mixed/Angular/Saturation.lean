module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Descent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The horizontal commutator forces a sharp norm bound on the next
layer. Equality of the spatial second moment excludes all its lower
components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open WallFilter WallFilter.Cone WallFilter.Ray
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Conjugation H} {l : Flow (Motion H)} {p A B : ℝ → H →L[ℂ] H}
    {x y : H} {d : ℝ}

local notation "T" => unitRadial J l p
attribute [local instance] InnerProductSpace.complexToReal

variable (h : Direction J l p A B)
include h

theorem horizontal_norm (hx : x ∈ layer T d) :
    2*d*‖x‖^2 ≤ ‖upward J p A B x‖^2 := by
  have hu := h.horizontal hx
  rw [bracket_apply,sub_eq_iff_eq_add] at hu
  have hh := h.up_pair (h.up_core (layer_core hx)) (layer_core hx)
  have hv := h.up_pair (layer_core hx) (h.down_core (layer_core hx))
  have he := congrArg (RCLike.re : ℂ → ℝ) hh
  have he' := congrArg (RCLike.re : ℂ → ℝ) hv
  rw [hu,← real_inner_eq_re_inner ℂ,← real_inner_eq_re_inner ℂ,
    inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_comm] at he
  rw [← real_inner_eq_re_inner ℂ,← real_inner_eq_re_inner ℂ,real_inner_self_eq_norm_sq] at he'
  linarith only [he,he',sq_nonneg ‖downward J p A B x‖]

theorem sharp (hp : WallFilter.Cone.Branch p) (hx : x ∈ layer T d) (hb : ‖bend J l p 1 x‖^2 ≤
    ‖part T d (bend J l p 1 x)‖^2) : fall J l p x = 0 := by
  let y := bend J l p 1 x
  have hv := part_mem T d y
  have he : ⟪part T d y,y⟫_ℝ = ‖part T d y‖^2 := by
    rw [← real_inner_self_eq_norm_sq,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,
      inner_part hv]
  have hz : part T d y = y := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real,he]
    have hu : ‖y‖^2 ≤ ‖part T d y‖^2 := hb
    have hl := sq_nonneg ‖part T d y - y‖
    rw [norm_sub_sq_real,he] at hl
    linarith
  rw [hz] at hv
  apply self_fall h.heats h.levels hp hx
  rw [bend_fall h.heats h.levels hx,energy_apply h.heats h.levels hv,sub_self,smul_zero,inner_zero_left]
  rfl

theorem saturated (hp : WallFilter.Cone.Branch p) (hx : x ∈ layer T 3) (hz : fall J l p x = 0)
    (hm : 2*‖bend J l p 1 (upward J p A B x)‖^2 = 3*‖bend J l p 1 x‖^2) :
    fall J l p (upward J p A B x) = 0 := by
  apply sharp h hp (h.up_layer hx)
  rw [bend_part_self h.heats h.levels (h.up_layer hx) zero_le_one]
  rw [pure_bend h.heats h.levels hp hx hz] at hm
  have hc : (1+1:ℝ)^(-(3:ℝ)) = 1/8 := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  have hd : (1+1:ℝ)^(-(3+1:ℝ)) = 1/16 := by
    rw [Real.rpow_neg (by norm_num),Real.rpow_add (by norm_num)]
    norm_num
  rw [hc,norm_smul,Real.norm_of_nonneg (by positivity)] at hm
  rw [hd,norm_smul,Real.norm_of_nonneg (by positivity)]
  ring_nf at hm ⊢
  linarith only [hm,horizontal_norm h hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end

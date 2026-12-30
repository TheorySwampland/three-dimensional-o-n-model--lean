module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Dichotomy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Control
import Mathlib.Tactic.NormNum

/-! On the Laurent line the marked series converges in norm. The inverse pairing reduces invertibility at one radius to the full radial resolvent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open scoped Ring
open Line

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Line

theorem marked_series {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (R t : V →L[ℝ] V) (hr : ‖t*R‖ < 1) :
    HasSum (fun n : ℕ => (t*R)^n * t) (Renew.markedSum R t) := by
  have hu := isUnit_one_sub_of_norm_lt_one hr
  have hv : IsUnit (1-R*t) := swap R t hu
  have ht : (1 - t*R) * t = t * (1 - R*t) := by
    rw [sub_mul,mul_sub,mul_one,one_mul,mul_assoc]
  have he : (1-t*R)⁻¹ʳ * t = Renew.markedSum R t := by
    rw [Renew.markedSum]
    calc
      _ = ((1-t*R)⁻¹ʳ * t) * ((1-R*t) * (1-R*t)⁻¹ʳ) := by
        rw [Ring.mul_inverse_cancel _ hv,mul_one]
      _ = _ := by
        rw [← mul_assoc,mul_assoc _ t,← ht,← mul_assoc,Ring.inverse_mul_cancel _ hu,one_mul]
  rw [← he]
  exact (hasSum_geom_series_inverse _ hr).mul_right _

omit [CompleteSpace H] in
theorem moving_term (R t : H →L[ℝ] H) (γ : ℝ) (n : ℕ) :
    (move 1 (γ • t) * move 0 R)^n * move 1 (γ • t) =
      move ((n:ℤ)+1) (γ^(n+1) • ((t*R)^n*t)) := by
  rw [move_mul,add_zero,move_pow,move_mul,smul_mul_assoc,smul_pow,smul_mul_assoc,
    mul_smul_comm,smul_smul,pow_succ]

end Line

/-- The coefficient of the marked series before division by the pairing. -/
def marked (t : H →L[ℝ] H) (f : E →L[ℝ] H) (g : H →L[ℝ] E) (D : E →L[ℝ] E) (n : ℕ) :
    E →L[ℝ] E := g.comp ((Channel.rest t f g D^n).comp (t.comp f))

/-- The entire marked series as an operator on two-sided sequences. -/
def series (γ : ℝ) (A : ℕ → E →L[ℝ] E) : Line E →L[ℝ] Line E :=
  ∑' n : ℕ, move ((n:ℤ)+1) (γ^(n+1) • A n)

variable {t : H →L[ℝ] H} {f : E →L[ℝ] H} {g : H →L[ℝ] E} {D : E →L[ℝ] E}
    {L γ : ℝ} (h : Control t f g D L) (hγ : 0 ≤ γ) (hL : γ ≤ L)

include h hγ hL

omit [CompleteSpace H] in
theorem shift_contract :
    ‖move 1 (γ • t) * move 0 (Renew.remainder f g D)‖ < 1 := by
  rw [move_mul,add_zero,smul_mul_assoc]
  refine (move_norm _ _).trans_lt ?_
  rw [norm_smul,Real.norm_of_nonneg hγ]
  exact ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans h.contract).trans_lt (by norm_num)

theorem series_eq :
    series γ (marked t f g D) = (move 0 g).comp ((Renew.markedSum
      (move 0 (Renew.remainder f g D)) (move 1 (γ • t))).comp (move 0 f)) := by
  let R := Renew.remainder f g D
  let X := Line H
  let Y := Line E
  let J : (X →L[ℝ] X) →L[ℝ] Y →L[ℝ] Y :=
    (ContinuousLinearMap.compL ℝ Y X Y (move 0 g)).comp
      ((ContinuousLinearMap.compL ℝ Y X X).flip (move 0 f))
  have hs := J.hasSum (Line.marked_series _ _ (shift_contract h hγ hL))
  unfold series
  refine HasSum.tsum_eq (hs.congr_fun fun n => ?_)
  symm
  change (move 0 g).comp ((((move 1 (γ • t) * move 0 R)^n * move 1 (γ • t))).comp (move 0 f)) = _
  rw [moving_term,move_comp,move_comp,add_zero,zero_add]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  change g (γ^(n+1) • ((t*R)^n) (t (f x))) = γ^(n+1) • g (((t*R)^n) (t (f x)))
  rw [map_smul]

theorem core_unit (ht : IsUnit (1 - move 1 (γ • t))) :
    IsUnit (move 0 (g.comp f) - series γ (marked t f g D)) := by
  have hr : Renew.remainder (move 0 f) (move 0 g) (move 0 D) = move 0 (Renew.remainder f g D) := by
    rw [Renew.remainder,Renew.remainder,move_comp,move_comp,zero_add,zero_add,map_sub,move_one]
  have hu : IsUnit (1 - Renew.remainder (move 0 f) (move 0 g) (move 0 D) * move 1 (γ • t)) := by
    rw [hr]
    exact swap _ _ (isUnit_one_sub_of_norm_lt_one (shift_contract h hγ hL))
  have hl : move 0 D * (move 0 g).comp (move 0 f) = 1 := by
    rw [move_comp,zero_add,move_mul,zero_add]
    exact (congrArg (move 0) h.dual).trans move_one
  have hr' : (move 0 g).comp (move 0 f) * move 0 D = 1 := by
    rw [move_comp,zero_add,move_mul,zero_add]
    exact (congrArg (move 0) h.dual').trans move_one
  have hh := (Renew.unmarked_iff _ _ _ _ hl hr' hu).mp ht
  rw [Renew.core,move_comp,zero_add,hr] at hh
  rw [series_eq h hγ hL]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end

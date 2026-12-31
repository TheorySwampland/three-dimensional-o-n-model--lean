module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Coordinate
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Aligned
import Mathlib.Tactic

/-! A flip reverses the local rotation parameter exactly when it
reverses the hidden spin at the differentiating site. Hence a blind
reading has a sign-odd derivative even at zero hidden amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts

open Conditional
open FixedCenter.Large.Sign (Blind flip flip_hidden flip_other unit_eq)
open LayerBridge.Capacity (Changes turn turn_zero turn_other turn_apply)

variable {T : Type} [DecidableEq T] {N : ℕ+} {c : Fin N} {i : T}

private theorem plane (hc : c ≠ 0) (i : T) (t : ℝ) (σ : T → Spin N) :
    (turn 0 c (Pi.single i 1) t σ i).val 0 =
      Real.cos t * (σ i).val 0 - Real.sin t * (σ i).val c ∧
    (turn 0 c (Pi.single i 1) t σ i).val c =
      Real.cos t * (σ i).val c + Real.sin t * (σ i).val 0 := by
  obtain ⟨hx,hy⟩ := FixedCenter.Large.Radial.turn_solve hc.symm t σ i
  simp only [turn_apply,Pi.single_eq_same,mul_one] at hx hy ⊢
  let v := (LayerBridge.Capacity.generator 0 c).rotation t (σ i).val
  constructor
  · linear_combination Real.cos t * hx - Real.sin t * hy - v 0 * Real.sin_sq_add_cos_sq t
  · linear_combination Real.sin t * hx + Real.cos t * hy - v c * Real.sin_sq_add_cos_sq t

private theorem away (c : Fin N) {i j : T} (hj : j ≠ i) (t : ℝ) (σ : T → Spin N) :
    turn 0 c (Pi.single i 1) t σ j = σ j := by
  apply Subtype.ext
  rw [turn_apply,Pi.single_eq_of_ne hj,mul_zero,PhaseDiagram.Infrared.Generator.rotation_zero_apply]

theorem flip_turn (hc : c ≠ 0) (i : T) (ε : T → ℤˣ) (t : ℝ) (σ : T → Spin N) :
    flip 0 ε (turn 0 c (Pi.single i 1) t σ) =
      turn 0 c (Pi.single i 1) (bit i ε * t) (flip 0 ε σ) := by
  funext j
  refine Subtype.ext (PiLp.ext fun k => ?_)
  by_cases hj : j = i
  · subst j
    by_cases hk : k = 0
    · subst k
      rw [flip_hidden,(plane hc i t σ).1,(plane hc i _ (flip 0 ε σ)).1,
        flip_hidden,flip_other _ _ _ hc,bit]
      rcases unit_eq (ε i) with h|h <;> simp [h]
      ring
    rw [flip_other _ _ _ hk]
    by_cases he : k = c
    · subst k
      rw [(plane hc i t σ).2,(plane hc i _ (flip 0 ε σ)).2,
        flip_hidden,flip_other _ _ _ hc,bit]
      rcases unit_eq (ε i) with h|h <;> simp [h]
    rw [turn_other hk he,turn_other hk he,flip_other _ _ _ hk]
  rw [away c hj]
  by_cases hk : k = 0
  · subst k
    rw [flip_hidden,flip_hidden,away c hj]
  rw [flip_other _ _ _ hk,flip_other _ _ _ hk,away c hj]

variable {X U : (T → Spin N) → ℝ}

theorem moves_flip (hc : c ≠ 0) (hx : Changes 0 c (Pi.single i 1) X U) :
    Moves c i (fun σ ε => X (flip 0 ε σ)) (fun σ ε => bit i ε * U (flip 0 ε σ)) := by
  intro ε t σ
  simp only [flip_turn hc]
  refine ((hx (bit i ε * t) (flip 0 ε σ)).comp t ((hasDerivAt_id' t).const_mul
    (bit i ε))).congr_deriv ?_
  rw [mul_one,mul_comm]

theorem derivative_flip (hc : c ≠ 0) (hb : Blind 0 X)
    (hx : Changes 0 c (Pi.single i 1) X U) (ε : T → ℤˣ) (σ : T → Spin N) :
    U (flip 0 ε σ) = bit i ε * U σ := by
  have he := moves_flip hc hx ε 0 σ
  simp only [hb ε] at he
  have h := (hx 0 σ).unique he
  rw [turn_zero] at h
  rw [h,← mul_assoc,← sq,bit_sq,one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts
end

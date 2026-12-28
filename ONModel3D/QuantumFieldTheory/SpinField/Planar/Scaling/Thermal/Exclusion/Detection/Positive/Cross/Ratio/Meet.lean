module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Full

/-! Two time readings agree if advancing each by the time of the
other gives the same vector. Injectivity lets one cancel the extra
positive time, so these agreements compose and have inverses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio

open Filter Function Real
open Selection.Threshold (Fiber)
open Mixing (RegularHeat)
open Delete.Exterior (Motion System)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {x : P.E}
  {d r s t b : ℝ} {J : ℕ}

def Meet (G : Motion P) (d : ℝ) (x : P.E) (s t : ℝ) : Prop :=
  step G t (G.orbit d x s) = step G s (G.orbit d x t)

theorem Meet.scale (h : Meet G d x s t) (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    Meet G d x (r*s) (r*t) := by
  apply smul_right_injective _ (rpow_pos_of_pos hr d).ne'
  dsimp only
  unfold Meet at h
  rw [← map_smul,← map_smul,← G.act d x hr hs,← G.act d x hr ht,
    covariant G hr ht,covariant G hr hs,h]

variable (h : System A G N J b) (hn : Tendsto N l atTop) (hh : RegularHeat P)

include h hn hh

theorem trans (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (h₁ : Meet G d x r s) (h₂ : Meet G d x s t) : Meet G d x r t := by
  unfold Meet at *
  apply injective G hs
  rw [commute h hn hh hs ht,h₁,commute h hn hh ht hr,h₂,commute h hn hh hr hs]

theorem later (hs : 0 < s) (ht : 0 < t) (he : Meet G d x s (s+t)) :
    step G t (G.orbit d x s) = G.orbit d x (s+t) := by
  apply injective G hs
  unfold Meet at he
  rwa [← add h hn hh ht hs,add_comm]

theorem earlier (hs : 0 < s) (ht : 0 < t)
    (he : step G t (G.orbit d x s) = G.orbit d x (s+t)) : Meet G d x s (s+t) := by
  unfold Meet
  rw [add h hn hh hs ht,commute h hn hh ht hs,he]

def times (d : ℝ) (x : P.E) : AddSubgroup ℝ where
  carrier := {a : ℝ | Meet G d x 1 (exp a)}
  zero_mem' := by change Meet G d x 1 (exp 0); rw [exp_zero]; rfl
  add_mem' := by
    intro a c ha hc
    change Meet G d x 1 (exp (a+c))
    rw [exp_add]
    have he := Meet.scale hc one_pos (exp_pos c) (exp_pos a)
    rw [mul_one] at he
    exact trans h hn hh one_pos (exp_pos a) (mul_pos (exp_pos a) (exp_pos c)) ha he
  neg_mem' := by
    intro a ha
    change Meet G d x 1 (exp (-a))
    have he := Meet.scale ha one_pos (exp_pos a) (exp_pos (-a))
    rw [mul_one,← exp_add,neg_add_cancel,exp_zero] at he
    exact Eq.symm he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A segment estimate can be used with an uncentered endpoint or
with a centered endpoint. The one-step maps in the interior are identical. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay

open Finset MeasureTheory Reference
open Meet.Reading (positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp)
open Reverse (Test along along_succ along_lift normAt normAt_nonneg normAt_mono normAt_sub)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m M t i j k r n : ℕ} {K : Channel (width m) A} {κ : ℝ} {q : ℕ → Letters A}
    {a b c B C D U : ℝ}

def Segment (q : ℕ → Letters A) (P : ℕ → Module.End ℝ (Test A M))
    (t r : ℕ) (C a : ℝ) (L : Module.End ℝ (Test A M)) :=
  ∀ j ≤ t, ∀ f : Test A M,
    normAt (q t) r (L (along P j (t-j) f)) ≤
      C*(1+(M:ℝ))*exp (-(a*((t:ℝ)-j)))*normAt (q j) (2*r) f

variable {P : ℕ → Module.End ℝ (Test A M)} {L : Module.End ℝ (Test A M)}
    {X : ℕ → Test A M}

theorem Segment.sum (h : Segment q P t r C a L) (hr : 1 ≤ r)
    (hp : ∀ S x, 0 < entries (q t) S x) (hc : 0 ≤ C)
    (h₀ : normAt (q 0) (2*r) (X 0) ≤ D)
    (he : ∀ j < t, normAt (q (j+1)) (2*r) (X (j+1)-P j (X j)) ≤ B*exp (-(a*j))) :
    normAt (q t) r (L (X t)) ≤
      C*(1+(M:ℝ))*(D + t*B*exp a)*exp (-(a*t)) := by
  let G := fun j => L (along P j (t-j) (X j))
  have hh (i : ℕ) (hi : i ≤ t) : normAt (q t) r (G i) ≤
      C*(1+(M:ℝ))*(D+i*B*exp a)*exp (-(a*t)) := by
    induction i with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero]
      have h' := h 0 hi (X 0)
      rw [Nat.cast_zero,sub_zero] at h'
      exact h'.trans ((mul_le_mul_of_nonneg_left h₀ (by positivity)).trans_eq (by ring))
    | succ i ih =>
      have hd : G (i+1) - G i = L (along P (i+1) (t-(i+1)) (X (i+1)-P i (X i))) := by
        unfold G
        rw [show t-i = t-(i+1)+1 by omega,along_succ,map_sub,map_sub]
      have hs := norm_triangle hp hr (G (i+1)) (G i)
      rw [hd] at hs
      have h' := (h _ hi _).trans (mul_le_mul_of_nonneg_left (he i hi) (by positivity))
      refine hs.trans ((add_le_add (ih (by omega)) h').trans_eq ?_)
      push_cast
      rw [show -(a*((t:ℝ)-(i+1))) = -(a*t)+a+a*i by ring,Real.exp_add,Real.exp_add,
        Real.exp_neg (a*i)]
      have := Real.exp_pos (a*i)
      field_simp
      ring
  simpa only [G,tsub_self,Reverse.along,LinearMap.id_apply] using hh t le_rfl

theorem gross (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (hr : 1 ≤ r) (hC : 1 ≤ C) (hs : ∀ j < t, K.push (q j) = q (j+1)) :
    Segment q (Reverse.predict hc hκ hq M) t r C 0 LinearMap.id := by
  intro j hj f
  have h := Reverse.along_contract hc hκ hq hr (t := t-j) (j := j)
    (fun i hi => hs _ (by omega)) f
  rw [Nat.add_sub_of_le hj] at h
  rw [zero_mul,neg_zero,Real.exp_zero,mul_one,LinearMap.id_apply]
  exact (h.trans (normAt_mono _ (by omega : r ≤ 2*r) _)).trans
    (le_mul_of_one_le_left (normAt_nonneg ..)
      (one_le_mul_of_one_le_of_one_le hC (by simp)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A supremum to second moment estimate with exponential gain and
two contraction bounds give exponential gain in any prescribed moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {N s k : ℕ} {p q : Letters A} {C c x : ℝ}

theorem normAt_interpolate (p : Letters A) (hk : 2 ≤ k) (f : Test A N) :
    normAt p k f ^ k ≤ normAt p 2 f * normAt p (2*k) f ^ (k-1) := by
  unfold normAt
  simpa only [Nat.cast_ofNat] using Meet.Reading.Orbit.Moment.interpolate hk
    (Transport.expand_memLp p (box N) f (2*k:ℕ))

private theorem tail_price (c x : ℝ) {D : ℝ} (hD : 0 < D) :
    D^2/(D*exp (c/2*x)) = exp (-(c/2*x))*D := by
  rw [Real.exp_neg]
  field_simp

private theorem cut_price (C x c D : ℝ) :
    C*exp (-(c*x))*(D*exp (c/2*x))+2*(exp (-(c/2*x))*D) =
      (C+2)*exp (-(c/2*x))*D := by
  have he : exp (-(c*x))*exp (c/2*x) = exp (-(c/2*x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = C*D*(exp (-(c*x))*exp (c/2*x))+2*(exp (-(c/2*x))*D) := by ring
    _ = _ := by rw [he]; ring

private theorem high_price (hC : 0 ≤ C) (hk : 2 ≤ k) {D : ℝ} (hD : 0 ≤ D) :
    (C+2)*exp (-(c/2*x))*D*(2*D)^(k-1) ≤
      ((C+2)*exp (-(c/(2*k)*x))*D)^k := by
  have ht : exp (-(c/(2*k)*x))^k = exp (-(c/2*x)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    have : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    field_simp
  have h₁ : 2*D ≤ (C+2)*D :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hD
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ (k-1))
    (by positivity : 0 ≤ (C+2)*exp (-(c/2*x))*D)).trans_eq ?_
  rw [mul_right_comm (C+2) (exp (-(c/2*x))),mul_right_comm (C+2) (exp (-(c/(2*k)*x))),
    mul_pow ((C+2)*D) (exp (-(c/(2*k)*x))) k,ht,
    mul_right_comm ((C+2)*D) (exp (-(c/2*x))),← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]

theorem interpolate (hk : 2 ≤ k) (hC : 0 ≤ C)
    (R : Test A N →ₗ[ℝ] Test A s)
    (hR : ∀ l : ℕ, 1 ≤ l → ∀ f, normAt q l (R f) ≤ 2*normAt p l f)
    (h : ∀ f, ∀ B ≥ (0:ℝ), (∀ y, |f y| ≤ B) → normAt q 2 (R f) ≤ C*exp (-(c*x))*B)
    (f : Test A N) :
    normAt q k (R f) ≤ (C+2)*exp (-(c/(2*k)*x))*normAt p (2*k) f := by
  let D := normAt p (2*k) f
  have hD : 0 ≤ D := normAt_nonneg _ _ _
  rcases hD.eq_or_lt with hzero | hD'
  · refine ((normAt_mono q (show k ≤ 2*k by omega) (R f)).trans (hR _ (by omega) f)).trans ?_
    change 2*D ≤ (C+2)*exp (-(c/(2*k)*x))*D
    rw [← hzero,mul_zero,mul_zero]
  let T := D*exp (c/2*x)
  have hT : 0 < T := by unfold T; positivity
  let g : Test A N := fun y => Spin.cut T (f y)
  have h₁ : normAt p 2 (f-g) ≤ exp (-(c/2*x))*D := by
    have he := Spin.cut_moment (p := p) hT f (k := 2) two_pos 1
    rw [pow_one] at he
    refine he.trans ((div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (normAt_nonneg p ((1+1)*2) f)
        (normAt_mono p (show (1+1)*2 ≤ 2*k by omega) f) 2) hT.le).trans_eq ?_)
    exact tail_price c x hD'
  have h₂ : normAt q 2 (R f) ≤ (C+2)*exp (-(c/2*x))*D := by
    have hr : R f = R g - (-R (f-g)) := by rw [map_sub,neg_sub,sub_sub_cancel]
    have hn : normAt q 2 (-R (f-g)) = normAt q 2 (R (f-g)) := by
      rw [normAt_two,normAt_two,← Meet.Correction.expand_apply,← Meet.Correction.expand_apply,
        map_neg,norm_neg]
    rw [hr]
    refine (normAt_sub q (by decide) _ _).trans ?_
    rw [hn]
    exact (add_le_add (h g T hT.le fun y => Spin.cut_bound hT.le _)
      ((hR 2 (by decide) _).trans (mul_le_mul_of_nonneg_left h₁ zero_le_two))).trans_eq
      (cut_price C x c D)
  refine (pow_le_pow_iff_left₀ (normAt_nonneg _ _ _)
    (mul_nonneg (by positivity) hD) (show k ≠ 0 by omega)).mp ?_
  exact (normAt_interpolate q hk _).trans ((mul_le_mul h₂
    (pow_le_pow_left₀ (normAt_nonneg _ _ _) (hR (2*k) (by omega) f) _) (pow_nonneg
      (normAt_nonneg _ _ _) _) (by positivity)).trans (high_price hC hk hD))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

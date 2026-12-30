module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Access
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar differences have sixth-power transfer up to a uniform
gradient error. Polar vectors have homogeneous transfer of power
strictly greater than two. The multiplier may vary from wall to wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Critical NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter

variable {g : Control} {a t q ε : ℝ} {P : ℝ → ℝ}

private theorem half_factor {B : ℝ} (hB : 4 ≤ B) (hq : 1 ≤ q) : B^(-q) ≤ 1/2 := by
  have hb : 1 ≤ B := le_trans (by norm_num) hB
  have h := rpow_le_rpow_of_exponent_le hb (neg_le_neg hq)
  rw [rpow_neg_one,← one_div] at h
  exact h.trans (one_div_le_one_div_of_le two_pos (by linarith only [hB]))

theorem Control.transfer (g : Control) (hat : a ≤ t) (hp : 0 ≤ P a)
    (hq : 1 ≤ q) (he : 0 ≤ ε)
    (h₁ : ∀ x ∈ Icc a t, ∃ B ∈ Icc 4 g.C, P (x + log B) ≤ B^(-q) * P x + ε)
    (h₂ : ∀ x ∈ Icc a t, P t ≤ g.C * P x) :
    P t ≤ g.C * (exp (q*g.span) * exp (-q*(t-a)) * P a + 2*ε) := by
  let Q (x : ℝ) := P x ≤ exp (-q*(x-a)) * P a + 2*ε
  have ha : Q a := by
    unfold Q
    rw [sub_self,mul_zero,exp_zero,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two he)
  have step (x : ℝ) (hx : x ∈ Icc a t) (_ : x+g.span ≤ t) (h : Q x) :
      ∃ B ∈ Icc 4 g.C, Q (x+log B) := by
    obtain ⟨B,hB,hm⟩ := h₁ x hx
    have hb : 0 < B := lt_of_lt_of_le (by norm_num) hB.1
    refine ⟨B,hB,hm.trans ((add_le_add (mul_le_mul_of_nonneg_left h
      (rpow_nonneg hb.le (-q))) le_rfl).trans ?_)⟩
    have hcost := mul_le_mul_of_nonneg_right (half_factor hB.1 hq) (mul_nonneg zero_le_two he)
    have heq : B^(-q) * exp (-q*(x-a)) = exp (-q*(x+log B-a)) := by
      rw [rpow_def_of_pos hb,← exp_add]
      congr 1
      ring
    rw [mul_add,← mul_assoc,heq,add_assoc]
    exact add_le_add le_rfl (by linarith only [hcost])
  obtain ⟨x,hx,hxt,h⟩ := g.walk hat ha step
  refine (h₂ x hx).trans (mul_le_mul_of_nonneg_left (h.trans (add_le_add
    (mul_le_mul_of_nonneg_right ?_ hp) le_rfl)) g.pos.le)
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hxt (zero_le_one.trans hq)])

variable {ν : Grid.Law} {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)} {T : ℝ}

private theorem exp_step {B : ℝ} (hB : 4 ≤ B) (x : ℝ) : exp (x + log B) = B * exp x := by
  rw [exp_add,exp_log (lt_of_lt_of_le (by norm_num) hB),mul_comm]

theorem Access.scalar_transfer (h : Access g ν Y O T) (ha : T ≤ a) (hat : a ≤ t)
    (hY : ∀ x ∈ Icc a t, Y x ∈ O) {X : Observable} (hX : Reading ν (exp a/2) X)
    (he : 0 ≤ ε) (hg : ∀ x ∈ Icc a t, m (exp x) (grad (exp x) X) ≤ ε) :
    prediction X ⌊exp t⌋₊ ≤ g.C * (exp (6*g.span) * exp (-6*(t-a)) *
      prediction X ⌊exp a⌋₊ + 2*(g.C*ε)) := by
  have read (x : ℝ) (hx : a ≤ x) :=
    hX.mono (div_le_div_of_nonneg_right (exp_le_exp.mpr hx) zero_le_two)
  refine g.transfer (P := fun x => prediction X ⌊exp x⌋₊) hat (prediction_nonneg ..)
    (q := 6) (by norm_num) (mul_nonneg g.pos.le he) ?_ ?_
  · intro x hx
    obtain ⟨B,hB,hs⟩ := h.scale _ (ha.trans hx.1) (hY x hx)
    refine ⟨B,hB,?_⟩
    rw [exp_step hB.1]
    exact (hs.scalar X (read x hx.1)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hg x hx) g.pos.le))
  intro x hx
  exact h.transfer _ (ha.trans hx.1) _ ((read x hx.1).mono (half_le_self (exp_pos _).le))
    _ (exp_le_exp.mpr hx.2)

theorem Access.polar_transfer (h : Access g ν Y O T) (ha : T ≤ a) (hat : a ≤ t)
    (hY : ∀ x ∈ Icc a t, Y x ∈ O) {V : Fin 3 → Observable}
    (hV : ∀ i, Reading ν (exp a/2) (V i)) (hp : Polar V) :
    m (exp t) V ≤ g.C * (exp ((2+4*g.δ)*g.span) * exp (-(2+4*g.δ)*(t-a)) * m (exp a) V) := by
  have read (x : ℝ) (hx : a ≤ x) (i : Fin 3) :=
    (hV i).mono (div_le_div_of_nonneg_right (exp_le_exp.mpr hx) zero_le_two)
  have hq : 1 ≤ 2+4*g.δ := by linarith only [g.gap.1]
  refine le_trans (g.transfer (P := fun x => m (exp x) V) hat (m_nonneg ..) hq
    (ε := 0) le_rfl ?_ ?_) (by rw [mul_zero,add_zero])
  · intro x hx
    obtain ⟨B,hB,hs⟩ := h.scale _ (ha.trans hx.1) (hY x hx)
    refine ⟨B,hB,?_⟩
    rw [exp_step hB.1,add_zero,show -(2+4*g.δ) = -2-4*g.δ by ring]
    exact hs.polar _ (read _ hx.1) hp
  intro x hx
  rw [m,m,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h.transfer _ (ha.trans hx.1) _
    ((read x hx.1 i).mono (half_le_self (exp_pos _).le)) _ (exp_le_exp.mpr hx.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

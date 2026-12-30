module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Block
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Separation
import Mathlib.Algebra.Order.Chebyshev

/-! A square bound uniform in the positions of the labels, after
averaging over those labels. Each choice of the last negative leg
gives the same average, even if the map to the vertices is not injective. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel

open Finset StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge NonGaussian.Bridge.Arm
open scoped BigOperators

variable {α I E : Type} [Fintype I] [Fintype E] (g : NonGaussian.Bridge.Graph I E)
    (f : α → I) {k : ℕ}

private noncomputable def term (b : Block α (k+1)) (j : Fin (k+1)) : ℝ :=
  fourier g.charge g.coupling (word f b * evaluation (f (b.2 j)) / evaluation (f (b.1 0))) *
    fourier g.charge g.coupling (evaluation (f (b.1 0)) / evaluation (f (b.2 j)))

private theorem word_step (b : Block α (k+1)) :
    fourier g.charge g.coupling (word f b) ≤ ∑ j, term g f b j := by
  let x := f ∘ b.1
  let y := f ∘ b.2
  have he : word f b / 1 = evaluation (x 0) * labels (List.ofFn (fun i : Fin k => x i.succ)) /
      labels (List.ofFn y) := by
    simp only [div_one,labels,List.map_ofFn,Fin.prod_ofFn,word,Exterior.signal,prod_div_distrib]
    rw [Fin.prod_univ_succ]
    rfl
  have h := fourier_leg g g.nonneg _ _ _ _ _ he
  rw [fourier_one,mul_one,legSum,List.map_ofFn,Fin.sum_ofFn] at h
  simpa only [Function.comp_apply,one_mul,x,y,term] using h

private theorem term_head (d : α × α) (b : Block α k) :
    term g f (join d b) 0 = fourier g.charge g.coupling (word f b) *
      fourier g.charge g.coupling (atom f d) := by
  rw [term,word_join]
  simp only [join,Fin.cons_zero,atom]
  rw [mul_comm (_ / _) (word f b),mul_assoc,div_mul_cancel,mul_div_cancel_right]

variable [Fintype α]

private theorem term_square (j : Fin (k+1)) : (𝔼 b, term g f b j ^ 2) =
    (𝔼 b : Block α k, fourier g.charge g.coupling (word f b)^2) *
      𝔼 d : α × α, fourier g.charge g.coupling (atom f d)^2 := by
  let e := Equiv.swap 0 j
  let E' : Block α (k+1) ≃ Block α (k+1) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr e.symm (Equiv.refl _))
  have hw (b) : word f (E' b) = word f b := by
    simp only [word,Exterior.signal,prod_div_distrib]
    exact congrArg (_ / ·) (Equiv.prod_comp e (fun i => evaluation (f (b.2 i))))
  calc
    _ = 𝔼 b : Block α (k+1), term g f b 0 ^ 2 := by
      refine Fintype.expect_equiv E' _ _ fun b => ?_
      have hj : (E' b).2 0 = b.2 j := congrArg b.2 (Equiv.swap_apply_left _ _)
      rw [term,term,hw,hj]
      rfl
    _ = _ := by
      rw [expect_join,Fintype.expect_mul_expect,expect_comm]
      simp only [term_head,mul_pow]

theorem word_square (k : ℕ) :
    (𝔼 b : Block α k, fourier g.charge g.coupling (word f b)^2) ≤
      (k.factorial:ℝ)^2 * (𝔼 d : α × α, fourier g.charge g.coupling (atom f d)^2)^k := by
  induction k with
  | zero => simp [word_zero,fourier_one]
  | succ k ih =>
    let A := 𝔼 d : α × α, fourier g.charge g.coupling (atom f d)^2
    have hA : 0 ≤ A := expect_nonneg fun _ _ => sq_nonneg _
    let c := (↑(k+1:ℕ) : ℝ)
    have hc : 0 ≤ c := Nat.cast_nonneg _
    calc
      _ ≤ 𝔼 b : Block α (k+1), c * ∑ j, term g f b j ^ 2 := by
        refine expect_le_expect fun b _ =>
          (pow_le_pow_left₀ (fourier_nonneg _ g.nonneg _) (word_step g f b) 2).trans ?_
        simpa only [card_univ,Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := univ) (f := term g f b)
      _ = c * (c * ((𝔼 b : Block α k, fourier g.charge g.coupling (word f b)^2) * A)) := by
        rw [← mul_expect,expect_sum_comm]
        simp only [term_square,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,c,A]
      _ ≤ c * (c * (((k.factorial:ℝ)^2 * A^k) * A)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ih hA) hc) hc
      _ = _ := by
        rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
        unfold c A
        ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The midpoint inner products and a single scaling period fix
the whole radial vector. The argument uses boundedness on a
fundamental interval and places no regularity condition on time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Real
open scoped InnerProductSpace

private theorem bounded_slope {g : ℕ → ℝ} {B : ℝ}
    (hB : ∀ n, g n ≤ B) (hstep : ∀ n, 2 * g (n+1) ≤ g n + g (n+2)) :
    g 1 ≤ g 0 := by
  by_contra! hg
  let d := g 1 - g 0
  have hd : 0 < d := sub_pos.mpr hg
  have hmono : Monotone (fun n => g (n+1) - g n) :=
    monotone_nat_of_le_succ fun n => by linarith only [hstep n]
  have hl (n : ℕ) : g 0 + n*d ≤ g n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : d ≤ g (n+1) - g n := hmono (Nat.zero_le n)
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [ih,he]
  obtain ⟨n,hn⟩ := exists_nat_gt ((B-g 0)/d)
  exact (not_lt_of_ge ((hl n).trans (hB n))) (by linarith only [(div_lt_iff₀ hd).mp hn])

private theorem constant_of_bounded_midpoint {f : ℝ → ℝ} {B : ℝ}
    (hB : ∀ u, f u ≤ B) (hmid : ∀ u v, 2 * f ((u+v)/2) ≤ f u + f v)
    (u v : ℝ) : f u = f v := by
  have hle (a b : ℝ) : f b ≤ f a := by
    let t (n : ℕ) := a + n * (b-a)
    have hstep (n : ℕ) : (t n+t (n+2))/2 = t (n+1) := by
      simp only [t,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      ring
    have h := bounded_slope (g := f ∘ t) (fun n => hB (t n)) fun n => by
      simpa only [Function.comp_apply,hstep] using hmid (t n) (t (n+2))
    simpa only [Function.comp_apply,t,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,
      add_zero,add_sub_cancel] using h
  exact le_antisymm (hle v u) (hle u v)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℝ → E} {η : ℝ}

theorem homogeneous (hper : ∀ z, x (z+1) = exp (-4) • x z)
    (hmid : ∀ u v, ⟪x u,x v⟫_ℝ = ‖x ((u+v)/2)‖ ^ 2) (hη : 0 ≤ η)
    (hcap : ∃ A : ℝ, ∀ z, ‖x z‖ ≤ A * exp (-(4*z) + η*|z|)) :
    ∀ z, x z = exp (-(4*z)) • x 0 := by
  let w (z : ℝ) := exp (4*z) • x z
  have hperiod : Function.Periodic w 1 := by
    intro z
    simp only [w,hper,smul_smul]
    rw [← exp_add,show 4*(z+1)+(-4) = 4*z by ring]
  have hinner (u v : ℝ) : ⟪w u,w v⟫_ℝ = ‖w ((u+v)/2)‖ ^ 2 := by
    have he : exp (4*v) * exp (4*u) = exp (4*((u+v)/2)) ^ 2 := by
      rw [← exp_add,sq,← exp_add]
      congr 1
      ring
    simp only [w,real_inner_smul_left,real_inner_smul_right,hmid,
      norm_smul,Real.norm_of_nonneg (exp_pos _).le,mul_pow]
    rw [← mul_assoc,he]
  obtain ⟨A,hA⟩ := hcap
  have hA₀ : 0 ≤ A := by simpa using (norm_nonneg (x 0)).trans (hA 0)
  have hbound (z : ℝ) : ‖w z‖ ≤ A * exp η := by
    let r := Int.fract z
    have hr : w r = w z := by
      simpa only [r,Int.fract,mul_one] using hperiod.sub_int_mul_eq (x := z) ⌊z⌋
    rw [← hr]
    simp only [w,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    calc
      _ ≤ exp (4*r) * (A * exp (-(4*r)+η*|r|)) :=
        mul_le_mul_of_nonneg_left (hA r) (exp_pos _).le
      _ = A * exp (η*|r|) := by
        rw [mul_left_comm,← exp_add,add_neg_cancel_left]
      _ ≤ A * exp η := by
        rw [abs_of_nonneg (Int.fract_nonneg z)]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_of_le_one_right hη (Int.fract_lt_one z).le)) hA₀
  have hsize (u v : ℝ) : ‖w u‖ ^ 2 = ‖w v‖ ^ 2 := by
    apply constant_of_bounded_midpoint (B := (A * exp η)^2)
      (fun z => pow_le_pow_left₀ (norm_nonneg _) (hbound z) 2)
    intro a b
    have hn := sq_nonneg ‖w a-w b‖
    rw [norm_sub_sq_real,hinner] at hn
    linarith only [hn]
  have hconst (u v : ℝ) : w u = w v := by
    rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real,hinner,
      hsize u v,hsize ((u+v)/2) v]
    ring
  intro z
  calc
    x z = exp (-(4*z)) • w z := by
      simp only [w,smul_smul,← exp_add,neg_add_cancel,exp_zero,one_smul]
    _ = exp (-(4*z)) • x 0 := by rw [hconst z 0]; simp [w]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end

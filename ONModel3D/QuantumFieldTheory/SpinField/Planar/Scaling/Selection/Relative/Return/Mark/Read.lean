module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Canonical.Register
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An insertion acts on scalar readings. One inverse gap per
insertion bounds the initial words, even for readings with no
coordinatewise norm on the full magnetic table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark

open Terminal Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)

variable {ι : Type} {R : Type*} (D : R → ι → R) (o : R → ℝ) (L : ι → ι → R)

def observe : Observation ι (ι × List ι) :=
  Canonical.register fun i j w => (o (w.foldl D (L i j)) : ℂ)

def readout {B : Type*} [Zero B] (p : R → B) : ι × List ι → B
  | (_,[]) => 0
  | (i,j :: w) => p (w.foldl D (L i j))

theorem first {B : Type*} [Zero B] (p : R → B) (i j : ι) :
    readout D L p ((observe D o L).shift ((observe D o L).row i) j) = p (L i j) :=
  rfl

variable {C : ℝ} {W : ℝ → R → ℝ}

private theorem price (hc : 0 < C)
    (hD : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → ∀ x i, W b (D x i) ≤ C/(b-a) * W a x)
    (hW : ∀ a, 0 ≤ a → a ≤ 1 → ∀ x, ‖o x‖ ≤ W a x)
    {t : ℝ} (ht : 0 < t) (w : List ι) (x : R) {a : ℝ}
    (ha : 0 ≤ a) (hb : a+w.length*t ≤ 1) :
    ‖o (w.foldl D x)‖ ≤ (C/t)^w.length * W a x := by
  induction w generalizing x a with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero] at hb
    simpa using hW a ha hb x
  | cons i w ih =>
    rw [List.foldl_cons,List.length_cons,pow_succ,mul_assoc]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hb
    have h₁ : a+t + w.length*t ≤ 1 := by linarith only [hb]
    have h₂ : a+t ≤ 1 := by
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ (w.length:ℝ)*t)).trans h₁
    have hu := hD a (a+t) ha (lt_add_of_pos_right _ ht) h₂ x i
    rw [add_sub_cancel_left] at hu
    exact (ih (D x i) (add_nonneg ha ht.le) h₁).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))

private theorem factorial (n : ℕ) :
    ((n:ℝ)+1)^n ≤ (Real.exp 1)^(n+1)*(n.factorial:ℝ) := by
  have h := (div_le_iff₀ (show 0 < (n.factorial:ℝ) by positivity)).mp
    (Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ (n:ℝ)+1) n)
  rwa [← Real.exp_natCast_mul,Nat.cast_add,Nat.cast_one,mul_one]

theorem one_loss [Fintype ι] (hc : 0 < C)
    (hD : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → ∀ x i, W b (D x i) ≤ C/(b-a) * W a x)
    (hW : ∀ a, 0 ≤ a → a ≤ 1 → ∀ x, ‖o x‖ ≤ W a x)
    (hL : ∀ i j, W 0 (L i j) ≤ C) :
    Scale.OneLoss (observe D o L) := by
  apply Canonical.one_loss
  intro i j
  refine ⟨C*Real.exp 1,by positivity,?_⟩
  intro w
  let n := w.length
  have ht : 0 < (1:ℝ)/((n:ℝ)+1) := by positivity
  have hb : (0:ℝ)+w.length*(1/((n:ℝ)+1)) ≤ 1 := by
    rw [zero_add,mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_right zero_le_one
  rw [Complex.norm_real]
  refine (price D o hc hD hW ht w (L i j) le_rfl hb).trans ?_
  calc
    _ ≤ (C/(1/((n:ℝ)+1)))^n*C := mul_le_mul_of_nonneg_left (hL i j) (by positivity)
    _ = C^(n+1)*((n:ℝ)+1)^n := by rw [div_div_eq_mul_div,div_one,mul_pow,pow_succ]; ring
    _ ≤ C^(n+1)*((Real.exp 1)^(n+1)*(n.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left (factorial n) (by positivity)
    _ = _ := by rw [mul_pow,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark
end

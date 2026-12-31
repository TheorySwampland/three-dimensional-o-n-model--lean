module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius.Envelope
import Mathlib.Tactic

/-! One application of the exact open-path equation lowers an integer
prefactor. No assumption on the size of the coupling or the width of
the period is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius

open Finset Sign FixedCenter.Large

variable {I : Type} [DecidableEq I] [Fintype I]
    {A : I → I → ℝ} {E : I → I → Prop} {U T : Finset I}
    {h b D : ℝ} {x : I → ℝ} {n : ℕ} {i : I} {z : ↥U → ℝ}

def source (A : I → I → ℝ) (h : ℝ) (i : I) (y : I → ℝ) :=
  h * mass A (fun _ => h) y + ∑ j, A i j * first A (fun _ => h) j y

theorem continuous_source (A : I → I → ℝ) (h : ℝ) (i : I) :
    Continuous (source A h i) :=
  (continuous_const.mul continuous_mass).add
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_first j))

variable (g : Region A E U T h x D)
include g

theorem Region.source_le (hn : Envelope A E U T h x D n) (hi : i ∈ U)
    (hc : Covers E U T h x i b) (hz : ∀ u, |z u| ≤ 1) :
    |x i^2 * source A h i (vary x z)| ≤ (1+D) * ((n+1:ℝ) * b * mass A (fun _ => h) x) *
      Real.exp (rate D * Wick.size z) := by
  let B := (n+1:ℝ) * b * mass A (fun _ => h) x * Real.exp (rate D * Wick.size z)
  have hb := g.field.le.trans hc.1
  have hp := (mass_pos (A := A) (c := fun _ => h) x).le
  have hp' := (mass_pos (A := A) (c := fun _ => h) (vary x z)).le
  have hB : 0 ≤ B := by unfold B; positivity
  have h₀ : 0 ≤ source A h i (vary x z) :=
    add_nonneg (mul_nonneg g.field.le hp') (sum_nonneg fun j _ =>
      mul_nonneg (g.nonneg _ _) (first_nonneg g.symm g.nonneg (fun _ => g.field.le) j _))
  have hs : x i ^ 2 * (h * mass A (fun _ => h) (vary x z)) ≤ B := by
    have hu : x i^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (g.unit i) 2
    exact (mul_le_of_le_one_left (mul_nonneg g.field.le hp') hu).trans
      ((mul_le_mul hc.1 (mass_le g.nonneg (fun _ => g.field.le) x hz) hp' hb).trans
        (g.relax hb _ hp))
  have ht (j : I) : x i^2 * (A i j * first A (fun _ => h) j (vary x z)) ≤ A i j * B := by
    rcases (g.nonneg i j).eq_or_lt with he|he
    · rw [← he,zero_mul,zero_mul,mul_zero]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (g.step_price hn hi hc hz (g.edge i j he)) he.le
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) h₀),source,mul_add,mul_sum]
  refine (add_le_add hs (sum_le_sum fun j _ => ht j)).trans ?_
  rw [← sum_mul]
  refine (add_le_add_right (mul_le_mul_of_nonneg_right (g.rows i) hB) _).trans_eq ?_
  unfold B
  ring

theorem Region.reduce (hn : Envelope A E U T h x D (n+1)) :
    Envelope A E U T h x D n := by
  intro i hi b hc z hz
  let f (w : ↥U → ℝ) := x i^2 * source A h i (vary x w)
  have hF : Continuous f := continuous_const.mul
    ((continuous_source A h i).comp (continuous_vary x))
  have hb := g.field.le.trans hc.1
  have hp := (mass_pos (A := A) (c := fun _ => h) x).le
  have hd : 0 < 1+D := add_pos_of_pos_of_nonneg one_pos g.bound
  have ht := Wick.sweep_le (i := (⟨i,hi⟩ : ↥U)) hF
    (show 0 ≤ (1+D) * (((↑(n+1) : ℝ)+1) * b * mass A (fun _ => h) x) by positivity)
    g.rate_pos (fun _ hw => g.source_le hn hi hc hw) hz
  rw [first_eq g.symm]
  change Wick.sweep i (source A h i) (vary x z) ≤ _
  rw [sweep _ _ _ (⟨i,hi⟩ : ↥U)]
  refine (le_abs_self _).trans (ht.trans ?_)
  rw [one_mul,rate,mul_comm (2:ℝ),mul_div_mul_left _ _ hd.ne']
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [div_le_iff₀ two_pos,Nat.cast_add,Nat.cast_one]
  linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hb) hp]

theorem Region.envelope : Envelope A E U T h x D 0 := by
  obtain ⟨n,hn⟩ := g.initial
  induction n with
  | zero => exact hn
  | succ n ih => exact ih (g.reduce hn)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius
end

module

public import ONModel3D.StatisticalMechanics.LeeYang.Potential
public import ONModel3D.StatisticalMechanics.LeeYang.Reading

/-! The response of every fixed mixed derivative to one wave operation,
continuity/cone-source.md, lines 69–83 and 105–113. Bounds on the
derivatives grow by at most a geometric factor per iteration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial MeasureTheory

variable {I : Type*} {N : ℕ+} {a : Fin N} {x v b : Axis I N → ℝ}

variable [Fintype I] {P Q : ℕ → MvPolynomial (Axis I N) ℝ}
    {W V : (I → Spin N) → ℂ} {M B : ℝ}

variable {E : Type*} [Fintype E] {u : E → Axis I N → ℝ} {τ : ℝ}

def expense (b : Axis I N → ℝ) (u : E → Axis I N → ℝ) : ℝ :=
  (mass b)^2 + ∑ i, (mass (u i))^2

theorem expense_nonneg (b : Axis I N → ℝ) (u : E → Axis I N → ℝ) :
    0 ≤ expense b u := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem continuous_gain (a : Fin N) (b : Axis I N → ℝ) (u : E → Axis I N → ℝ) :
    Continuous (gain a b u) :=
  (continuous_finsetSum _ fun i _ => (continuous_signal a (u i)).pow 2).sub
    ((continuous_signal a b).pow 2)

theorem Reads.twice (h : Reads a x P W M) (hv : v none = 0) :
    Reads a x (fun m => dir v (dir v (P m))) (fun σ => (signal a v σ)^2 * W σ)
      (M * (mass v)^2) := by
  rw [mul_comm M,sq,mul_assoc]
  simpa only [sq,mul_assoc] using (h.differentiate hv).differentiate hv

theorem Reads.step (h : Reads a x P W M) (hx : x none = 1)
    (hb : b none = 0) (hu : ∀ i, u i none = 0) :
    Reads a x (fun m => LeeYang.step none b u 0 (P m))
      (fun σ => gain a b u σ * W σ) (M * expense b u) := by
  have hsum := Reads.sum (a := a) (x := x)
    (R := fun i m => dir (u i) (dir (u i) (P m)))
    (U := fun i σ => (signal a (u i) σ)^2 * W σ)
    (D := fun i => M * (mass (u i))^2) Finset.univ (fun i _ => h.twice (hu i))
  have hdiff := ((h.twice hb).sub hsum).lift hx
  simpa only [LeeYang.step,wave,add_zero,map_one,one_mul,neg_sub,gain,sub_mul,
    Finset.sum_mul,expense,mul_add,Finset.mul_sum] using hdiff

theorem Reads.iterate (h : Reads a x P W M) (hx : x none = 1)
    (hb : b none = 0) (hu : ∀ i, u i none = 0) (n : ℕ) :
    Reads a x (fun m => (LeeYang.step none b u 0)^[n] (P m))
      (fun σ => (gain a b u σ)^n * W σ) (M * (expense b u)^n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simpa only [Function.iterate_succ_apply',pow_succ',mul_assoc,
      mul_comm ((expense b u)^n) (expense b u)] using ih.step hx hb hu

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end

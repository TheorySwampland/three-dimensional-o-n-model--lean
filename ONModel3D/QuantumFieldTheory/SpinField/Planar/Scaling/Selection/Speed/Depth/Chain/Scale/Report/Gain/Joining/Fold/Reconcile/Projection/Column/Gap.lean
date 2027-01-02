module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Bundle.Recovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the one-letter estimates against a bounded report. The price of
the weak replacement is the only term that needs the larger radius
of the interior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Filter Finset Real
open Exchange.Cost (Rate)
open scoped Classical

variable {k j P n : ℕ} {p : Rate k} {σ δ η : ℝ}

def cost (p : Rate k) (n j : ℕ) := p.η j * n * p.M j^n

def error (p : Rate k) (n j : ℕ) := (n:ℝ) * (506*p.B j^5*p.E j) * p.B j^n

def size (p : Rate k) (n j : ℕ) := p.B j^n

theorem size_pos (p : Rate k) (n j : ℕ) : 0 < size p n j :=
  pow_pos (exp_pos _) _

theorem costs (h : Bundle.Small p P j) (hn : n ≤ P) :
    cost p n j + error p n j + 2*p.τ j*size p n j ≤ exp (-(p.decay/2)*j) := by
  have hb := (size_pos p n j).le
  have hB : 0 < p.B j := exp_pos _
  have hτ : 0 < p.τ j := exp_pos _
  have hE : 0 < p.E j := exp_pos _
  have hη : 0 < p.η j := exp_pos _
  have hM : 0 < p.M j := exp_pos _
  have he := Wedge.tolerance_pos k
  have hf := mul_nonneg he.le (show 0 ≤ error p n j by unfold error; positivity)
  have ht := one_le_exp_iff.mpr (mul_nonneg p.low_pos.le (Nat.cast_nonneg j))
  refine le_trans ?_ (h n hn)
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) ht)
  unfold cost error size at *
  linarith only [hf, show 0 ≤ p.η j * n * p.M j^n by positivity]

theorem gap (h : Bundle.Small p P j) (hn : n ≤ P) (hδ : δ ≤ 1)
    (hη : η ≤ p.τ j) (hσ : 0 < σ) (hs : σ ≤ p.decay/4) :
    (1+δ)*error p n j + 2*η*size p n j + cost p n j * exp (σ*j) ≤
      2 * exp (-(p.decay/4)*j) := by
  have hc : 0 ≤ cost p n j := by unfold cost Rate.η Rate.M; positivity
  have he : 0 ≤ error p n j := by unfold error Rate.B Rate.E; positivity
  have ht : 0 ≤ p.τ j := (exp_pos _).le
  have hb := (size_pos p n j).le
  have hu : 1 ≤ exp (σ*j) :=
    one_le_exp_iff.mpr (mul_nonneg hσ.le (Nat.cast_nonneg _))
  have h₁ := mul_le_mul_of_nonneg_right ((show 1+δ ≤ 2 by linarith only [hδ]).trans
    (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) hu)) he
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hη.trans (le_mul_of_one_le_right ht hu)) (by norm_num : (0:ℝ) ≤ 2)) hb
  have h₃ := le_mul_of_one_le_right hc hu
  have h₄ := le_mul_of_one_le_right (show 0 ≤ 2*p.τ j*size p n j by positivity) hu
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (costs h hn) (exp_pos (σ*j)).le) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  · linarith only [h₁,h₂,h₃,h₄,hc,show 0 ≤ 2*p.τ j*size p n j by positivity]
  rw [← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end

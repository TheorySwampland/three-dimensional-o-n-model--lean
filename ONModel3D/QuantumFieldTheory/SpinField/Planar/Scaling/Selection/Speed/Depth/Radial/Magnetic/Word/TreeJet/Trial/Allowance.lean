module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Chain.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single size restriction absorbs the errors at all wall projections, independently of the final test radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Network Network.Diagram
open Filter Finset Real WordJet PowerSeries
open Arm (Rate Segment Split bill total)
open scoped Classical Topology

variable {s : Shape} {A B θ η : ℝ} {x : Data s}
    {T C r D z q H M ε c δ L : ℝ} {a : Rate} {m n j k : ℕ}
open Network.Flow.Mark (Book)
variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {E : ℕ → ℝ} {N : ℕ → ℕ}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction} {v : Direction} {α : ℝ}

def loss (H c d : ℝ) (j : ℕ) := exp (H*d-c*j)

omit [Fintype κ] [DecidableEq κ] in
theorem allowance (F : Flow.Frame κ) (hc : 0 < c) (H L : ℝ) :
    ∃ D ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start D (F.size t),
      (1+L)*loss H c (F.size t) j ≤ exp (-(c/2)*j) := by
  obtain ⟨D,hD,h⟩ := Arm.allowance F (le_refl 1) one_pos hc (H+|L|)
  refine ⟨D,hD,fun t j hj => ?_⟩
  have ht : 1 ≤ F.size t := Flow.expense_nonneg _ _
  have he : 1+L ≤ exp (|L| *F.size t) := by
    linarith only [add_one_le_exp (|L| *F.size t),le_abs_self L,
      le_mul_of_one_le_right (abs_nonneg L) ht]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_add,show |L| *F.size t+(H*F.size t-c*j) =
    (H+|L|)*F.size t-c*j by ring]
  simpa only [Layer.price,one_pow,mul_one] using h t j hj

def Approximation (F : Flow.Frame κ) (a : Rate) (L M ε : ℝ)
    (k j : ℕ) (t : F.Tone) (α η : ℝ) (v : Direction) :=
  ∃ u : Direction, |coeff k v - coeff k u| ≤ η ∧
    ∃ w p, Prices F.protect F.ratio.val (Tree.drawing t.val.val) a L M ε η
      (testNorm k (Arm.test α k j) u) w p

omit [Fintype κ] [DecidableEq κ] in
theorem Approximation.trial (h : Approximation F a L M ε k j t α (loss H c (F.size t) j) v)
    (hb : Balance a L M ε) (hc : 0 < c)
    (he : (1+L)*loss H c (F.size t) j ≤ exp (-(c/2)*j)) :
    a.Trial F k j t α (c/2) H v := by
  obtain ⟨u,hu,w,p,hp⟩ := h
  refine ⟨u,hu.trans (exp_le_exp.mpr ?_),_,
    mul_nonneg (zero_le_one.trans hb.scale) (exp_pos _).le,he,
    hp.split hb (exp_pos _).le⟩
  linarith only [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end

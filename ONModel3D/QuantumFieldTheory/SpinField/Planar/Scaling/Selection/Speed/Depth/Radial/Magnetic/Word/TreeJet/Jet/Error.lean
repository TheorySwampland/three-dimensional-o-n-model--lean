module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Trade clipped marginal tails against the available second moment on the entire box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k n p j : ℕ} {r δ R M K α : ℝ} {v w x y : Direction}

variable {a b : ℝ}

def expense (k : ℕ) (r δ R a b : ℝ) (x y v w : Direction) :=
    2*a*testNorm k r (x*w-y*v)
    + R*(3*|a-b| + a*testNorm k r (w-clip k r δ w)^2 + a*testNorm k r (v-clip k r δ v)^2)
    + R⁻¹*(a*testNorm k r x^2 + 4*(a*testNorm k r y^2) + 3*(b*testNorm k r y^2))

theorem row_error (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (h : coeff 0 w = 1)
    (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    testNorm k r (C a*x-C b*y*ratio k r δ v w) ≤ expense k r δ R a b x y v w := by
  refine (row_cost hδ hd h ha).trans ?_
  unfold expense
  linarith only [mass_square hR ha hb (testNorm k r y),
    mul_le_mul_of_nonneg_left (weighted_square hR (testNorm k r x)
      (testNorm k r (w-clip k r δ w))) ha,
    mul_le_mul_of_nonneg_left (weighted_square hR (testNorm k r y)
      (testNorm k r (v-clip k r δ v))) ha]

variable {O : Type} [Fintype O]

def gap (k : ℕ) (r δ : ℝ) (a b : O → ℝ) (x y v w : O → Direction) (o : O) :=
  C (a o)*x o - C (b o)*y o*ratio k r δ (v o) (w o)

def square (k : ℕ) (r : ℝ) (a : O → ℝ) (v : O → Direction) :=
  ∑ o, a o*testNorm k r (v o)^2

def cut (k : ℕ) (r δ : ℝ) (v : O → Direction) (o : O) := v o - clip k r δ (v o)

def defect (k : ℕ) (r : ℝ) (a : O → ℝ) (x y v w : O → Direction) :=
  ∑ o, a o * testNorm k r (x o*w o-y o*v o)


theorem gap_sum {a b : O → ℝ} {x y v w : O → Direction}
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (h : ∀ o, coeff 0 (w o) = 1)
    (hR : 0 < R) (ha : ∀ o, 0 ≤ a o) (hb : ∀ o, 0 ≤ b o) :
    ∑ o, testNorm k r (gap k r δ a b x y v w o) ≤
      2*defect k r a x y v w +
      R*(3*(∑ o, |a o-b o|) + square k r a (cut k r δ w) + square k r a (cut k r δ v)) +
      R⁻¹*(square k r a x + 4*square k r a y + 3*square k r b y) := by
  refine le_trans (sum_le_sum (fun o _ =>
    row_error (x := x o) (y := y o) (v := v o) hδ hd (h o) hR (ha o) (hb o))) ?_
  simp only [expense,defect,square,cut,sum_add_distrib,mul_sum,mul_assoc,mul_add,le_refl]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end

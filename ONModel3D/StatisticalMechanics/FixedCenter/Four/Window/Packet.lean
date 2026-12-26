module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Plane

/-! Regroup a local packet by plane or by endpoint. Increasing a
terminal coupling changes only the local multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

def phase (a : ℝ) (p : Bool) := if p then a else 0

variable (G : Graph N V E) (e : E)

def site (σ : V → Spin N) (i : Arm) :=
  G.A σ (Leaf.corner G.u G.v (e,i.1)) i.2

def first (σ : V → Spin N) (p : Bool) := G.A σ (G.u e) p

def second (σ : V → Spin N) (p : Bool) := G.A σ (G.v e) p

def bump (a : ℝ) (L : Arm → ℝ) (x : Sample m) (σ : V → Spin N) :=
  ∏ i : Arm, Complex.exp (((L i - 1 : ℝ) : ℂ) *
    coupling G a x i (σ (Leaf.corner G.u G.v (e,i.1))))

def original (a : ℝ) (σ : V → Spin N) :=
  ratio G.β a (first G e σ true) (second G e σ true)

theorem packet_one (s a : ℝ) (x : Sample m) (σ : V → Spin N) :
    packet G e s a 1 x σ =
      ∏ p, plane G.β s (phase a p) (first G e σ p) (second G e σ p) (x.1 p)
        (Polar.last (x.2 (true,p))) (Polar.last (x.2 (false,p))) := by
  simp only [packet, insertions, side, Fintype.prod_bool, tip, strip, coupling, angle, phase,
    first, second, Graph.A, spin, plane_split, ← Normal.dot_bond, Pi.one_apply,
    Complex.ofReal_one, one_mul, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true,
    ite_false, neg_zero]
  ring

theorem tip_bump (s a : ℝ) (L : Arm → ℝ) (x : Sample m) (i : Arm) (y : Spin N) :
    tip G s a L x i y = tip G s a 1 x i y *
      Complex.exp (((L i - 1 : ℝ) : ℂ) * coupling G a x i y) := by
  rw [tip, tip, ← Complex.exp_add, Pi.one_apply, Complex.ofReal_one, Complex.ofReal_sub,
    Complex.ofReal_one]
  congr 1
  ring

theorem packet_bump (s a : ℝ) (L : Arm → ℝ) (x : Sample m) (σ : V → Spin N) :
    packet G e s a L x σ = packet G e s a 1 x σ * bump G e a L x σ := by
  unfold packet insertions side bump
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, tip_bump G s a L, Leaf.corner,
    Bool.false_eq_true,
    ite_false, ite_true]
  ring

theorem packet_bias (s a : ℝ) (L : Arm → ℝ) (x : Sample m) (σ : V → Spin N) :
    packet G e s a L x σ =
      insertions G e s a L x σ * (strip G e a σ * original G e a σ) := by
  simp only [packet, strip, original, ratio, first, second, Graph.A, ite_true, ← Normal.dot_bond,
    ← Complex.exp_add]
  congr 2
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end

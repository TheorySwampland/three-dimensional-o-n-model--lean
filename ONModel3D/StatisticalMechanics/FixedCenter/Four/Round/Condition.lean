module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Row

/-! Local numerical obligations attached to a single visit. They separate
the choice of exponents from the integrals for the corresponding scan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

/-- Descend to a smaller entrance bound, or retain the previous one. -/
inductive Transfer (a : ℝ) (j : ℕ) (r s : Row) : Prop
  | keep (freq : s.D ≤ r.D)
  | lower (test : r.byTwo = false) (cut : a + 0.0002 ≤ r.L)
      (freq : s.D ≤ r.e - 0.001 - 4*a)
  | detail (start : j = 0) (range : 1.72 ≤ a) (test : r.byTwo = true)
      (prob : r.b = 8.8 + 2*a) (cut : r.L = 4.01) (freq : s.D ≤ 2*a - 3.36)

/-- The three ways to pay the term with a single-site denominator. -/
inductive Mass (a : ℝ) (r : Row) : Prop
  | regular (test : r.byTwo = false) (price : 8.005 ≤ Q - r.b + r.D - 2*r.L)
  | split (test : r.byTwo = false) (high : 8.005 ≤ Q - r.b - 2*a)
      (low : 8.005 ≤ Q - r.b + (r.e - 0.001 - 4*a) - 2*r.L)
  | harmonic (test : r.byTwo = true) (price : 8.005 ≤ Q - r.b)
      (mean : 8.005 ≤ Q - r.b - r.L + 2*a)
      (dev : 8.005 ≤ Q - r.b - r.L + (r.e/2 - 0.0002))

/-- The first alternative uses the mean of Z. The second uses the
preceding cutoff and the tower property. -/
inductive Mixed (a : ℝ) (j : ℕ) (r : Row) : Prop
  | normal (first : 8.005 ≤ 2*a + (r.e/2 - 0.0002))
      (second : 8.005 ≤ a + 2*r.e/3 - 0.0004)
  | tower (i : ℕ) (z : ℝ) (succ : i+1 = j) (test : (program a i).byTwo = false)
      (le : z ≤ a) (mean : 8.005 ≤ a + (program a i).D + (program a i).L + z)
      (dev : 8.005 ≤ a + r.e - 0.0004 - 2*z)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end

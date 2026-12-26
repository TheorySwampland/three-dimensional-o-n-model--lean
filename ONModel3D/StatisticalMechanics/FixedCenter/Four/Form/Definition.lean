module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak.Phi
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Source
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Slope

/-! The two-path coefficient, including the density of the noisy record.
See anisotropy/virtual.md (7)–(8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}

def q (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (c : Fin N)
    (S : Finset T) (w : T → ℝ) (i j : S) (ξ : S → ℝ) : ℝ :=
  Bridge.M (Pivot.J β p) (Pivot.u a h) (Pivot.f β p a b s h c S ξ) b
    (Pivot.lift w) (.inr i) (.inr j)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form
end

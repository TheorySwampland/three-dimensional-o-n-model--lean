module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Table

/-! Finite graph comparisons for tables of planar charges, section 2 of the survey
`decay-vanish.md`: the deficit `S` of traceaxis/exchange.md, the masses `M P` of
replica/coefficient.md with all negative labels in one window, and the arm masses of
replica/ward.md. The graph is finite with nonnegative couplings and zero field, the
number of components is arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph

open Product (table)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+}

/-- The two-point function `V f g` of two windows. -/
def two (u v : E → I) (J : E → ℝ) (i j : Fin N) (f g : I → ℝ) : ℝ := table u v J i j {f} {g}

/-- The deficit `S p f g = V p f * V p g - ⟨z p ^ 2 * conj (z f) * conj (z g)⟩ / 2`. -/
def deficit (u v : E → I) (J : E → ℝ) (i j : Fin N) (p f g : I → ℝ) : ℝ :=
  two u v J i j p f * two u v J i j p g - table u v J i j {p, p} {f, g} / 2

/-- The mass `M P = ⟨P * exp (conj (z W))⟩`; only the term of total charge zero remains. -/
def mass (u v : E → I) (J : E → ℝ) (i j : Fin N) (W : I → ℝ) (P : Multiset (I → ℝ)) : ℝ :=
  table u v J i j P (Multiset.replicate P.card W) / P.card.factorial

/-- The mass of `k` arms from `p` to `h`. -/
def arm (u v : E → I) (J : E → ℝ) (i j : Fin N) (p : I → ℝ) (k : ℕ) (h : I → ℝ) : ℝ :=
  mass u v J i j h (Multiset.replicate k p)

/-- The share of one end of `k` arms moved from `W` to `q`. -/
def share (u v : E → I) (J : E → ℝ) (i j : Fin N) (p : I → ℝ) (k : ℕ) (W q : I → ℝ) : ℝ :=
  table u v J i j (Multiset.replicate k p) (q ::ₘ Multiset.replicate (k - 1) W) /
    table u v J i j (Multiset.replicate k p) (Multiset.replicate k W)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph
end

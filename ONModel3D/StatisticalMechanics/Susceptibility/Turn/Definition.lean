module

public import ONModel3D.StatisticalMechanics.Susceptibility.Field

/-! Contact and current terms for the two rotation planes in slice (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open LeeYang

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) (f : V → ℝ) (p q : Fin N)

/-- Oriented current in the plane of axes `p` and `q`. -/
def current (e : E) (σ : V → Spin N) : ℝ :=
  A.J e * ((σ (A.u e)).val p * (σ (A.v e)).val q - (σ (A.u e)).val q * (σ (A.v e)).val p)

/-- The second variation on a single edge, with the sign of the energy. -/
def contact (e : E) (σ : V → Spin N) : ℝ :=
  A.J e * ((σ (A.u e)).val p * (σ (A.v e)).val p + (σ (A.u e)).val q * (σ (A.v e)).val q)

def flow (b : E → ℝ) (σ : V → Spin N) : ℝ := ∑ e, b e * current A p q e σ

/-- Negative partition curvature divided by the unperturbed partition function. -/
def P (b : E → ℝ) : ℝ :=
  mean (A.action f) fun σ => (∑ e, b e ^ 2 * contact A p q e σ) - flow A p q b σ ^ 2

def gap (b : E → ℝ) : ℝ := P A f A.i A.j b - P A f A.k A.j b

def polar (b c : E → ℝ) : ℝ := (gap A f (b+c) - gap A f (b-c)) / 4

def grad (φ : V → ℝ) (e : E) : ℝ := φ (A.v e) - φ (A.u e)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end

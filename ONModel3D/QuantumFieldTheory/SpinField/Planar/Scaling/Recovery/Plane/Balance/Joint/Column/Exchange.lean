module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Exchange.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Modes
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Slab.Weight

/-! Crossed column expansions give a common reciprocal weight for the
actual angular time slabs, with the residual gap paid in operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix Heat.Board
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

variable {I J E F K O U : Type} [Fintype I] [Fintype J] [Fintype E] [Fintype F]
    [Fintype K] [Fintype O] [Fintype U] [DecidableEq I] [DecidableEq J] [DecidableEq E]
    [DecidableEq F] [DecidableEq U] [DecidableEq K]

theorem reciprocal (e : I × J ≃ E × F)
    (A : U × K → Matrix I I ℝ) (B : U × K → Matrix J J ℝ)
    (C : O × K → Matrix E E ℝ) (D' : O × K → Matrix F F ℝ) (L : ℕ)
    (h : ∀ p, crossLayer A B p = (crossLayer C D' p).submatrix e e)
    {a b : ℝ} (ha : Rank (onWord C L) a) (hb : Rank (onWord D' L) b)
    (hA : (reflected A).PosSemidef) (hB : (reflected B).PosSemidef)
    (k r : ℕ) {c : ℝ} (hc : 4 * ((reflected A)^k).trace^2 * ((reflected B)^k).trace^2 * (a*b) < c) :
    ∃ H : Matrix (Fin L → U) (Fin L → U) ℝ, H.PosDef ∧
      Real.sqrt ((Time.active A L (4*k+r) * (H ⊗ₖ H)).trace *
        (Time.active B L (4*k+r) * (H ⊗ₖ H)⁻¹).trace) ≤
          ‖reflected A‖^r * ‖reflected B‖^r * c^2 := by
  exact Joint.reciprocal (Time.slab A L) (Time.slab B L)
    (Time.interval A (4*k+r)) (Time.interval B (4*k+r)) (reflected A) (reflected B)
    hA (reshuffle_reflected_nonneg A) hB (reshuffle_reflected_nonneg B) k r
    (Time.reflected_interval A (4*k+r)) (Time.reflected_interval B (4*k+r))
    (exchange e A B C D' L h ha hb) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end

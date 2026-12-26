module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready.Mark
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready.Payment
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Cost

/-! Combine the exchange gain with the entropy of the selected edges,
using the edge-to-vertex ratio only in this last estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready

open MeasureTheory Four.Stream
open Regime (C b R)
open Leaf (Side)

variable {N : ℕ+} {V E : Type}
  {G : Graph N V E} {v : E → ℝ} {t : ℝ} {n : ℕ}

variable [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]

theorem entropy (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hd : Fill.Degree G) (hc : Fintype.card E = 3 * Fintype.card V)
    (hr : ∀ e, Radial.Control G v (2*n) (Ito.size (b t) n) e) :
    Shift.Entropy (law G v t n) (G.law (2*n) (Ito.size (b t) n)) (D G.β * Fintype.card V * t^2) := by
  have hp := payment G.pos r (Nat.cast_nonneg (α := ℝ) (Fintype.card E))
    (count r hv hn hr)
  have hg := Tilted.gain_le G (fun e => 2 * v e) (u := 2*t)
    (by linarith only [r.half]) (field hv)
  intro F U hF hU hUF
  have he := (valid r hv hn).entropy hd (C G.β t ^ 2) (2 * Real.log t⁻¹) hF hU hUF
  refine (he.trans (add_le_add (add_le_add hg hp) le_rfl)).trans_eq ?_
  rw [log_expense r, hc, D]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready
end

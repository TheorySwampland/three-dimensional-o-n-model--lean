module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Zero

/-! Every priced coordinate has a single analytic representative modulo the same stationary ideal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Letter.Period.Magnetic.Print (scaled)
open UniqueCFT.Rigidity.Arc (scalar complexSeries)

variable {τ : Type} {H : Frame τ} {q : H.Tables} (T : Gain H q) {r : ℕ}

def Extends (Z : Fin r → MvPowerSeries (Fin r) ℝ)
    (Y : Family → MvPowerSeries (Fin r) ℝ) (b : Wide) : Prop :=
  ∃ x : (Fin r → ℝ) → Table.Map H.Tone, AnalyticAt ℝ x 0 ∧ x 0 = H.slice T.sheet b.width ∧
    ∀ i, complexSeries (Fin r) (scaled H (T.raised Y) b.val i) -
      _root_.UniqueCFT.Rigidity.Arc.scalar (fun z => x z i) ∈
      forceIdeal (fun j => complexSeries (Fin r) (Z j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end

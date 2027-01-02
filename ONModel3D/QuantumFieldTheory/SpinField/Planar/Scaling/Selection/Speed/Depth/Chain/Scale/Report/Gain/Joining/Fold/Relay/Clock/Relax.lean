module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Relax the terminal bounds to one set of constants for simultaneous absorption over all stopping indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open WordJet

variable {Ω κ : Type} [Fintype Ω] [Fintype κ] {S : System Ω κ}
    {n k : ℕ} {O X : Ω → Direction} {B R ρ U V W U' V' W' : ℝ}

theorem relax (h : Lag.Terminal S B R O X n k ρ U V W 0)
    (hρ : 0 ≤ ρ) (hu : U ≤ U') (hv : V ≤ V') (hw : W ≤ W') :
    Lag.Terminal S B R O X n k ρ U' V' W' 0 := by
  refine ⟨h.start.trans hu,?_,?_⟩
  · exact fun i hi b l hl hk => (h.positive i hi b l hl hk).trans
      (mul_le_mul_of_nonneg_right hv (pow_nonneg hρ _))
  exact fun i hi b => (h.constant i hi b).trans
    (add_le_add (mul_le_mul_of_nonneg_right hw (pow_nonneg hρ _)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end

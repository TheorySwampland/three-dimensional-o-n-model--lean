module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The retained coefficients are linear in the last reading even after subtracting the whole remaining arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Near

open Filter Finset PowerSeries WordJet
open Lag (observed Terminal)
open scoped Classical

variable {Ω κ : Type} [Fintype Ω] [Fintype κ] {S : System Ω κ}
    {i k n : ℕ} {B R F A Z ρ U : ℝ} {X G O O' : Ω → Direction}

theorem arm_sub (S : System Ω κ) (O O' : Ω → Direction) (i n : ℕ) (a : κ) :
    S.arm (O-O') i n a = S.arm O i n a - S.arm O' i n a := by
  let Y := S.transfer (i+1) n (S.inside i a)
  have he := map_sub (Relay.pairing S.law Y) O O'
  change S.law.law (Y*(O-O')) = S.law.law (Y*O)-S.law.law (Y*O') at he
  rw [mul_comm Y,mul_comm Y O,mul_comm Y O'] at he
  exact he

theorem term_sub (S : System Ω κ) (O O' : Ω → Direction) (B : ℝ) (i n : ℕ) (b : κ) :
    S.term B (O-O') i n b = S.term B O i n b - S.term B O' i n b := by
  simp only [System.term,System.bridge,arm_sub,sub_mul,sum_sub_distrib,mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Near
end

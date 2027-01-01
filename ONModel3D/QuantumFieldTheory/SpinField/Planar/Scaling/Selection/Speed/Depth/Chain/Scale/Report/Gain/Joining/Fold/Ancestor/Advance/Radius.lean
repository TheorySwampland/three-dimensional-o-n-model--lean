module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Charge every intermediate radius against the same lifted row, with no dependence on the last radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Update.Power (Pair)
open Reverse (Test)
open Marginal

variable {A : Type} [Fintype A] {s d n : ℕ}

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Update.Dual (Priced)
open Reverse (lift normAt)
open Real (exp)

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    {M k r a : ℕ} {B D c ρ : ℝ}

theorem tail_charge {F : Reverse.Row A s} (hp : Update.Dual.Priced q r a B F)
    (hr : 0 < r) (hB : 0 ≤ B) (hD : 0 < D) (hc : 0 < c) (hρ : 2*c ≤ ρ)
    (hn : n ≤ M) (hs : M ≤ s) (u : ∀ j, n ≤ j → Test A j)
    (hu : ∀ j, M ≤ j → j < s → ∀ h : n ≤ j,
      normAt q r (u (j+1) (Nat.le_succ_of_le h) - lift (Nat.le_succ j) (u j h)) ≤
        D*exp (-(ρ*j))) :
    |F (u s (hn.trans hs)) - F (lift hs (u M hn))| ≤
      D*(B*(2^a*Reverse.mass a c*exp (-(c*M)))) := by
  have ht := Update.Dual.tail hp hB hc hρ hn hs (fun j h => D⁻¹ • u j h)
  have hb := ht (fun j hj h' h => by
    rw [map_smul,← smul_sub,Posterior.norm_scale _ hr,abs_of_pos (inv_pos.mpr hD),
      inv_mul_le_iff₀ hD]
    exact hu j hj h' h)
  simp only [map_smul,smul_eq_mul] at hb
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hD),inv_mul_le_iff₀ hD] at hb
  exact hb

def fullRow (R : Reverse.Row A s) (F : ℕ → Reverse.Row A s) : ℕ → Reverse.Row A s
  | 0 => R
  | j+1 => F j

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end

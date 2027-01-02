module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Parent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Calibrate a band whose two families of outer predictions both depend on the insertion center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Finset PowerSeries WordJet
open Lag (Terminal band budget fraction observed compare_terminal mean_parent)
open scoped Classical

variable {Ω κ I Y : Type} [Fintype Ω] [Fintype κ] [Fintype I] [Fintype Y]
    {S : I → System Ω κ} {B R : ℝ} {X : I → Ω → Direction}
    {N k : ℕ} {ρ F A L Z η T M J : ℝ}

theorem calibrate [Nonempty Y] (q : Fin (N+1)) (a : κ) (y : Y → I)
    (fine coarse : I → Ω → Direction)
    (current target : ℝ)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hZ : 0 ≤ Z) (hη : 0 ≤ η)
    (hl : ∀ h < k, ‖band S B R X N h‖ ≤ L)
    (hf : ∀ c, Terminal (S c) B R ((S c).outside q a - fine c) (X c) q k ρ F A Z η)
    (hp : ∀ j, Terminal (S (y j)) B R ((S (y j)).outside q a - coarse (y j))
      (X (y j)) q k ρ F A Z η)
    (ht : ∀ c, |current - coeff k (observed (S c) B R (fine c) (X c) q)| ≤ T)
    (hm : |(∑ j, coeff k (observed (S (y j)) B R (coarse (y j)) (X (y j)) q)) -
      Fintype.card Y * target| ≤ Fintype.card Y * M) :
    (∀ c, |band S B R X N k (q,c,a) - current| ≤
      budget κ k ρ F A L + T + fraction κ N ρ Z η * ‖band S B R X N k‖) ∧
    |current - target| ≤
      2 * budget κ k ρ F A L + T + M + 2 * fraction κ N ρ Z η * ‖band S B R X N k‖ := by
  have hv := compare_terminal (F := F) hρ hρ' hA hL hZ hη hl
  have hu c : |band S B R X N k (q,c,a) - current| ≤
      budget κ k ρ F A L + T + fraction κ N ρ Z η * ‖band S B R X N k‖ := by
    have he := hv q c a _ (hf c)
    exact (abs_sub_le _ _ _).trans
      ((add_le_add he ((abs_sub_comm ..).trans_le (ht c))).trans_eq (by ring))
  refine ⟨hu,?_⟩
  exact (parent _ _ y current target hu (fun j => hv q (y j) a _ (hp j)) hm).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end

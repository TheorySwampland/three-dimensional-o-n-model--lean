module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Calibrate the original columns by one common coarse observation per radius. Each comparison uses the very columns whose maximum is absorbed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Finset PowerSeries WordJet
open Relay (System)
open scoped Classical

variable {Ω κ C : Type} [Fintype Ω] [Fintype κ] [Fintype C]
    {S : C → System Ω κ} {B R : ℝ} {X : C → Ω → Direction}
    {N k : ℕ} {ρ F A L Z η T M : ℝ}

theorem calibrate {Y : Type} [Fintype Y] [Nonempty Y]
    (q : Fin (N+1)) (a : κ) (y : Y → C)
    (fine : C → Ω → Direction) (coarse : Ω → Direction)
    (current parent : ℝ)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hZ : 0 ≤ Z) (hη : 0 ≤ η)
    (hl : ∀ h < k, ‖band S B R X N h‖ ≤ L)
    (hf : ∀ c, Terminal (S c) B R ((S c).outside q a - fine c) (X c) q k ρ F A Z η)
    (hp : ∀ j, Terminal (S (y j)) B R ((S (y j)).outside q a - coarse)
      (X (y j)) q k ρ F A Z η)
    (ht : ∀ c, |current - coeff k (observed (S c) B R (fine c) (X c) q)| ≤ T)
    (hm : |(∑ j, coeff k (observed (S (y j)) B R coarse (X (y j)) q)) -
      Fintype.card Y * parent| ≤ Fintype.card Y * M) :
    (∀ c, |band S B R X N k (q,c,a) - current| ≤
      budget κ k ρ F A L + T + fraction κ N ρ Z η * ‖band S B R X N k‖) ∧
    |current - parent| ≤
      2 * budget κ k ρ F A L + T + M + 2 * fraction κ N ρ Z η * ‖band S B R X N k‖ := by
  have hv := compare_terminal (F := F) hρ hρ' hA hL hZ hη hl
  have hu c : |band S B R X N k (q,c,a) - current| ≤
      budget κ k ρ F A L + T + fraction κ N ρ Z η * ‖band S B R X N k‖ := by
    have h := hv q c a _ (hf c)
    have h₀ := ht c
    have hz := abs_sub (band S B R X N k (q,c,a) - coeff k (observed (S c) B R (fine c) (X c) q))
      (current - coeff k (observed (S c) B R (fine c) (X c) q))
    rw [sub_sub_sub_cancel_right] at hz
    exact hz.trans ((add_le_add h h₀).trans_eq (by ring))
  refine ⟨hu,?_⟩
  have hh j : |current - coeff k (observed (S (y j)) B R coarse (X (y j)) q)| ≤
      2 * budget κ k ρ F A L + T + 2 * fraction κ N ρ Z η * ‖band S B R X N k‖ := by
    have h := hv q (y j) a _ (hp j)
    have hz := abs_sub (band S B R X N k (q,y j,a) -
      coeff k (observed (S (y j)) B R coarse (X (y j)) q)) (band S B R X N k (q,y j,a) - current)
    rw [sub_sub_sub_cancel_left] at hz
    exact hz.trans ((add_le_add h (hu (y j))).trans_eq (by ring))
  exact (mean_parent _ hh hm).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end

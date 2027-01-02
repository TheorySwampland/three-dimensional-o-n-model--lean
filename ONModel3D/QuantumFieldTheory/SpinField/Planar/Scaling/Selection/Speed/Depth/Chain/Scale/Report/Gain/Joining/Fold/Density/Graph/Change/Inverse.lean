module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Change.Matrix
import Mathlib.Tactic.Ring

/-! Use the same reduced radius for both inverse matrices and for the difference of their exact inverses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change

open Finset WordJet PowerSeries
open Meet.Graph (Entries inverse_difference)
open Cut.Wall (feeAt fee_ge_one)
open scoped Classical

variable {α β κ : Type} [Fintype κ] [DecidableEq κ] {W : Cut.Wall α β κ}
    {f g h : Multiset α → Direction} {k L : ℕ} {H K M E δ : ℝ}

omit [Fintype κ] [DecidableEq κ] in
theorem matrix (hw : W.Bounded L H) (hK : 1 ≤ K) (hM : 1 ≤ M) (he : 0 ≤ E)
    (hh : W.Checks (fun w => testNorm k 1 (h w) ≤ E * K^(w.card+1))) :
    Entries (testNorm k M⁻¹) (W.matrix C h) (E * Cut.Wall.cost L H K) := by
  refine hw.matrix hK he (fun x => by simp [testNorm]) ?_
  exact fun i j z => (Cut.Program.contract _ hM).trans (hh i j z)

theorem inverse (hw : W.Bounded L H) (hK : 1 ≤ K) (hM : 1 ≤ M) (hs : W.Stable f)
    (hf : W.Checks (fun w => testNorm k 1 (f w) ≤ M * K^(w.card+1))) :
    Entries (testNorm k (M * feeAt κ L H K)⁻¹) (Arm.inverse (W.matrix C f)) 8 :=
  (wall_bound (g := fun _ => 0) hw hs hK hM (le_refl 0) hf (fun _ _ _ => by simp)).1

theorem inverse_gap (hw : W.Bounded L H) (hK : 1 ≤ K) (hM : 1 ≤ M) (hd : 0 ≤ δ)
    (hs : W.Stable f) (hs' : W.Stable g)
    (hf : Entries (testNorm k M⁻¹) (Arm.inverse (W.matrix C f)) 8)
    (hg : Entries (testNorm k M⁻¹) (Arm.inverse (W.matrix C g)) 8)
    (hfg : W.Checks (fun w => testNorm k 1 (f w-g w) ≤ δ * K^(w.card+1))) :
    Entries (testNorm k M⁻¹) (Arm.inverse (W.matrix C f) - Arm.inverse (W.matrix C g))
      (δ * price κ L H K) := by
  have hb : Entries (testNorm k M⁻¹) (W.matrix C g - W.matrix C f) (δ * Cut.Wall.cost L H K) := by
    rw [Cut.Wall.matrix_sub]
    refine matrix hw hK hM hd ?_
    intro i j z
    rw [← neg_sub,map_neg_eq_map]
    exact hfg i j z
  have hh := inverse_difference hs'.1 (mul_eq_one_comm.mp hs.1) hf hg hb
  exact fun i j => (hh i j).trans_eq (by unfold price; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change
end

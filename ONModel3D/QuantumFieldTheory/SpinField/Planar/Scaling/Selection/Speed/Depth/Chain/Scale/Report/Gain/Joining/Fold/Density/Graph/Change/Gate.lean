module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Change.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Change.Product

/-! Control a varied gate and its two unvaried inverses on the same disk, using the original table on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change

open Finset WordJet PowerSeries
open Meet.Graph (Entries)
open Cut.Wall (feeAt fee_ge_one)
open scoped Classical

variable {α β κ : Type} [Fintype κ] [DecidableEq κ] {W : Cut.Wall α β κ}
    {f g h : Multiset α → Direction} {k L : ℕ} {H K M E δ : ℝ}

theorem gate_bound (hw : W.Bounded L H) (hK : 1 ≤ K) (hM : 1 ≤ M) (he : 0 ≤ E)
    (hd : 0 ≤ δ) (hs : W.Stable f) (hs' : W.Stable g)
    (hf : W.Checks (fun w => testNorm k 1 (f w) ≤ M * K^(w.card+1)))
    (hg : W.Checks (fun w => testNorm k 1 (g w) ≤ M * K^(w.card+1)))
    (hfg : W.Checks (fun w => testNorm k 1 (f w-g w) ≤ δ * K^(w.card+1)))
    (hh : W.Checks (fun w => testNorm k 1 (h w) ≤ E * K^(w.card+1))) (i j : κ) :
    Rated (testNorm k (M * feeAt κ L H K)⁻¹) (cap κ L H K) E δ
      (Arm.inverse (W.matrix C f) i j) (Arm.inverse (W.matrix C g) i j)
      (gate W f h i j) (gate W g h i j) := by
  have ha := one_le_mul_of_one_le_of_one_le hM (fee_ge_one (κ := κ) L H hK)
  have hx := inverse hw hK hM hs hf
  have hy := inverse hw hK hM hs' hg
  have hx' := inverse_gap hw hK ha hd hs hs' hx hy hfg
  have hb := matrix hw hK ha he hh
  have h₈ : 8 ≤ cap κ L H K :=
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_left ..))
  have hp : price κ L H K ≤ cap κ L H K :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_left ..))
  have hq : loss κ L H K ≤ cap κ L H K := le_max_right ..
  exact ⟨⟨(hx i j).trans h₈,(hy i j).trans h₈,(hx' i j).trans (mul_le_mul_of_nonneg_left hp hd)⟩,
    ⟨(sandwich hx hb i j).trans (mul_le_mul_of_nonneg_left hp he),
     (sandwich hy hb i j).trans (mul_le_mul_of_nonneg_left hp he),
     (sandwich_gap hx hy hb hx' i j).trans
       (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq he) hd)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Phase.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Natural

/-! One uniform translation for every disclosure on the same joint sample.
Every subwindow sees precisely the prescribed schedule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile

open Finset Carrier.Balance
open UniqueCFT.Report (Law)
open scoped Classical

abbrev Residue (p R : ℕ) := Phase.Cell (Phase.period p (Phase.depth (box (8*R))))

def θ (p R : ℕ) : Law (Residue p R) := Carrier.Spin.uniform _

def phase (p R s : ℕ) : Residue p R → Fin s → Site := fun t _ => Phase.lift t

theorem θ_mean (p R : ℕ) (i : Site) (f : Finset Site → ℝ) :
    (θ p R).mean (fun t => f (Phase.before p (box (8*R)) i (Phase.lift t))) =
      (Phase.schedule p).mean (box (8*R)) i f := by
  change (∑ t : Residue p R, (Fintype.card (Residue p R) : ℝ)⁻¹ *
    f (Phase.before p (box (8*R)) i (Phase.lift t))) =
    (∑ t : Residue p R, f (Phase.before p (box (8*R)) i (Phase.lift t))) /
      Fintype.card (Residue p R)
  rw [← mul_sum,div_eq_mul_inv,mul_comm]

theorem θ_window (p R : ℕ) {i : Site} {W : Finset Site} (hi : i ∈ W)
    (hw : W ⊆ box (8*R)) (f : Finset Site → ℝ) :
    (θ p R).mean (fun t => f (Phase.before p W i (Phase.lift t))) =
      (Phase.schedule p).mean W i f := by
  rw [← (Phase.schedule p).restrict hi hw f, ← θ_mean]
  simp only [Phase.before_inter p hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile
end

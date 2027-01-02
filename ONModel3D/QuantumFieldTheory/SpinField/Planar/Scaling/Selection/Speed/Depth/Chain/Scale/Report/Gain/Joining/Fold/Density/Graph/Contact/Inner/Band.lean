module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Stamp

/-! Use one and the same offset for the point and its two reference pairs. The cell is chosen from the relative displacement before either orientation is translated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner

open Critical Network Network.Flow Finset MeasureTheory
open Flow.Mark (Space Book Leg)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open WordJet (Direction testNorm)
open PowerSeries (C coeff)
open scoped Matrix Classical Topology

variable {κ : Type} (F : Frame κ) (N : Tuning κ) (g : Sphere)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4300
def band (n : ℕ) : Set (Point 2) :=
  {v | F.pit N g * (F.ratio.val^(n+1))⁻¹ ≤ radius v ∧
    radius v < F.pit N g * (F.ratio.val^n)⁻¹}

theorem shifted (x : Point 2) (n : ℕ) :
    band F N (x,g.2) n = band F N g n := rfl

theorem shells (O : Flow.Family) (d : Fin 2) (n : ℕ) (v : Point 2) :
    (((O,g,d),n),v) ∈ F.shells N ↔ v-g.1 ∈ band F N g n := Iff.rfl

theorem pit_sink (n : ℕ) :
    F.pit N (F.sink n g) = F.pit N g * (F.ratio.val^n)⁻¹ := by
  change (F.finer (N.core+N.hollow)).val * (F.ratio.val^(-(n:ℤ)) * g.2.val) =
    (F.finer (N.core+N.hollow)).val * g.2.val * (F.ratio.val^n)⁻¹
  rw [zpow_neg,zpow_natCast,mul_comm _ g.2.val,mul_assoc]

theorem band_sink (n m : ℕ) :
    band F N (F.sink n g) m = band F N g (n+m) := by
  ext v
  simp only [band,Set.mem_ofPred_eq,pit_sink,mul_assoc,← mul_inv,← pow_add,Nat.add_assoc]

theorem measurable_band (n : ℕ) : MeasurableSet (band F N g n) := by
  have he : band F N g n =
      (fun v : Point 2 => (((Flow.vacant,(0,g.2),(0:Fin 2)),n),v)) ⁻¹' F.shells N := by
    ext v
    rw [Set.mem_preimage,shells]
    simp only [sub_zero,shifted]
  rw [he]
  exact (measurable_const.prodMk measurable_id) (F.measurableSet_shells N)

theorem integrable (n : ℕ) (a : Spacing) (f : Site → ℝ) :
    IntegrableOn (fun z => f (address a.val 0 z)) (band F N g n) := by
  refine Exterior.Measured.Input.integral_on_cells a 0 f
    (F.pit N g * (F.ratio.val^n)⁻¹) fun z hz => ?_
  rw [sub_zero]
  exact hz.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner
end

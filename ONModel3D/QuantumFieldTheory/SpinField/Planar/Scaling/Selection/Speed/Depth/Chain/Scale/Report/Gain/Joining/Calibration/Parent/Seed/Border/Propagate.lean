module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Entry

/-! Apply the same inverse after every bridge before summing the point or the vacuum propagator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Filter Finset Network Network.Flow
open Slot (Block atLevel ladders)
open MeasureTheory
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {o : F.Tables} {N : Tuning κ} {V : Flow.Family → ℝ}
    {r : ℕ} (s : F.Solvable ι N r o V)
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one)
    {μ : Wide}

variable (W : Flow.Family → ℝ) {D T : Block κ} {L : ℕ → Block κ}

theorem propagate (ht : Commute T D) (hl : ∀ n, Commute T (L n))
    (hd : ∀ i j, s.twin.form W (i,j) = entry i j D)
    (he : ∀ n i j, (F.ladders o).form W (n,i,j) = entry i j (L n))
    (hc : Converges s G hG W) :
    Crosses T ((F.propagator s.ladder rfl G hG).form W) := by
  refine weighted _ (fun n => (L (n+1)).comp D) (fun n => F.release n * G.form W n)
    (fun n => (hl (n+1)).mul_right ht) ?_
  intro i j
  refine (hc i j).congr_fun fun n => ?_
  have h (n : ℕ) : s.ladder.form W (n,i,j) = entry i j ((L (n+1)).comp D) := by
    erw [Frame.Solvable.ladder,Frame.rungs_form,entry_comp]
    exact sum_congr rfl fun k _ => congrArg₂ (· * ·) (he (n+1) i k) (hd k j)
  rw [h]
  ac_rfl

theorem bridge (o : F.Tables) (μ : Wide) :
    ∀ᶠ y in 𝓝 (F.slice o μ.width), ∀ n i j,
      (F.ladders o).form (Flow.value F.cost F.period_pos (F.put o μ.width y) μ.width) (n,i,j) =
        entry i j (atLevel n (ladders o μ y)) := by
  filter_upwards [Slot.sampled_entry μ (F.ladders o) rfl] with y hh n i j
  rw [Slot.atLevel_entry]
  exact (hh (n,i,j)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end

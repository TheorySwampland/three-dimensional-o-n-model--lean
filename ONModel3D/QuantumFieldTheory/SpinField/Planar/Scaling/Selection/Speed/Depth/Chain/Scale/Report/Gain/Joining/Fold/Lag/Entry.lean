module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.PeriodData

/-! Separate the three finite readings of the solver. Fold and ladder projections are evaluated on their own symbols before specializing to the measured table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Finset Network
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Topology

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {N : Tuning κ} {o : F.Tables} (Y : Flow.Family → ℝ)

theorem folded_value (S : F.Quantity o (ℕ × (κ × κ))) (hS : S.weight = Flow.Weight.one)
    (P : ι × κ → ℝ) (Q : κ × ι → ℝ) (j : ℕ) (a b : ι) :
    (F.folded S hS P Q).form Y (j,a,b) =
      ∑ p : κ × κ, S.form Y (j,p.1,p.2) * (P (a,p.1) * Q (p.2,b)) := rfl

theorem rung_value (h : F.Paid N F.bound) (S : F.Quantity o (κ × κ))
    (hS : S.weight = Flow.Weight.one) (j : ℕ) (a b : κ) :
    (F.rungs S hS).form Y (j,a,b) =
      F.rung (j+1) * ∑ i, bridgeMatrix F Y (j+1) a i * S.form Y (i,b) := by
  rw [Frame.rungs_form,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Frame.ladders_form h,mul_assoc]
  rfl

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem sampled_value {I : Type} [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (S : F.Quantity o I) (hS : S.weight = Flow.Weight.one) (u : Wide) :
    ∀ᶠ x in 𝓝 (F.slice o u.width), ∀ i,
      S.sampled u (F.put o u.width x) i =
        S.form (Flow.value F.cost F.period_pos (F.put o u.width x) u.width) i := by
  have ht : Tendsto (F.put o u.width) (𝓝 (F.slice o u.width)) (𝓝 o) := by
    simpa only [F.put_slice] using (Flow.Slot.put_analytic o u (F.slice o u.width)).continuousAt.tendsto
  filter_upwards [ht.eventually S.eval] with x hx i
  have he := hx u i
  rw [hS,Flow.Weight.one_level,mul_one] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end

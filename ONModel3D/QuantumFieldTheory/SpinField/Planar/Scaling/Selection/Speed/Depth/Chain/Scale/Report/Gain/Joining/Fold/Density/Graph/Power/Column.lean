module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart

/-! The static sequence is analytic on the original tone chart, with simultaneous formulas for every shell length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Network.Flow (Frame Wide Tuning)
open Meet.Resolvent (Sequence)
open PowerSeries (C)
open scoped Classical Topology

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {o : F.Tables} {u : Wide}

theorem column_analytic (u : Wide) (S : F.Quantity o ℕ) :
    AnalyticAt ℝ (column u S) (F.slice o u.width) := by
  have hs := S.analytic.comp_of_eq (Flow.Slot.put_analytic o u _) (F.put_slice o u.width)
  exact (fill.analyticAt _).comp (((Boundary.slice ℕ u).analyticAt _).comp hs)

theorem column_formula (u : Wide) (S : F.Quantity o ℕ) (hS : S.weight = Flow.Weight.one) :
    ∀ᶠ z in 𝓝 (F.slice o u.width), ∀ j, column u S z ((),j) =
      S.form (Flow.value F.cost F.period_pos (F.put o u.width z) u.width) j := by
  filter_upwards [(Flow.Slot.put_limit o u).eventually S.eval] with z hz j
  have h := hz u j
  rw [hS,Flow.Weight.one_level,mul_one] at h
  exact (column_apply u S z j).trans h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end

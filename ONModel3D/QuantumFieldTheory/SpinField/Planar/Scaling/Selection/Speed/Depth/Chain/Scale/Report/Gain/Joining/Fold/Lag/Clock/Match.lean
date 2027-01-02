module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Gram

/-! Read the two finite inputs at their own offsets. A single neighborhood controls every arm, with no condition on the times of unrelated words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Filter Network
open Reconcile (byPeriod)
open scoped Topology

namespace Schedule

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Flow.Wide)
    (T : Schedule F)

set_option maxHeartbeats 1400000

theorem match_arm (hp : F.Paid N F.bound) :
    ∃ W ∈ 𝓝 (T.base o u), ∀ X ∈ W, ∀ Y ∈ W, ∀ (j : ℕ) (θ : ℤ → Table.Map F.Tone),
      (∀ d : T.Index, X d = θ (-(d.val:ℤ))) →
      (∀ d : T.Index, Y d = θ (-((((j+1)*F.long+d.val:ℕ):ℤ)))) →
      ∀ a c, armRead j a c (multiply B (T.chart o u X) (T.inverse o u Y)) = arm B u j a c θ := by
  obtain ⟨W,hW,h⟩ := eventually_iff_exists_mem.mp ((T.chart_eq o u hp).and (T.gram_eq o u hp))
  refine ⟨W,hW,?_⟩
  intro X hX Y hY j θ h₁ h₂ a c
  apply multiply_arm
  · apply (h X hX).1
    intro q
    rw [h₁,T.bridge_time,Reconcile.bridge_read]
  · have hi : T.gram o u Y = Reconcile.Projection.rawGram F (byPeriod o u j θ) := by
      apply (h Y hY).2
      intro q
      rw [h₂,T.gram_time,Reconcile.gram_read]
    intro i k
    rw [inverse,hi,Reconcile.gram_form B u hp]
    rfl

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end

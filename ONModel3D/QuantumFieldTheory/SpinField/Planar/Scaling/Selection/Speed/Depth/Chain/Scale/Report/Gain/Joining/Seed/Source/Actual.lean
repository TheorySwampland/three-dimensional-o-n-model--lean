module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Source.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Arrival

/-! The law from microscopic translation and the law used in the
root potential are the limit of the very same finite experiments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Filter MeasureTheory Reference
open Recovery.Letter (Word)
open Translation (LocalSeries Fast Smooth Bounded Removal Represents Series)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {c : Controls} {W : Series (Word A m)} {t : ℝ}
    {ι : Type*} {l : Filter ι} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    {e : ∀ i, Experiment (Word A m) (Ω i)} {X : ℕ → Removal (Word A m)}

theorem Source.actual [l.NeBot] (h : Source l e c)
    (ha : LocalSeries l (fun i => Translation.Experiment.reports (e i)) W t)
    (hf : Fast X W) (hs : Smooth X) (hb : Bounded W) :
    ∃ p : Letters (Word A m), Represents W p t ∧ Homogeneous p ∧ Origin c p := by
  obtain ⟨p,hr,hm,hq⟩ := Translation.arrives e ha hf hs hb
  exact ⟨p,hr,hm,h.initial hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end

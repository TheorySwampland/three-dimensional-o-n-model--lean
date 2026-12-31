module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Smooth

/-! A common finite tilted experiment supplies both the homogeneous microscopic law and the seed tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Meet.Restart (Tight)

variable {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {μ : FieldLaw 2} {U : Reader A} {P : ℕ → Sensor (Field 2) A} {T : ℕ → Tilt A}
    {δ K s t B : ℝ} {v : A → ℂ → ℂ}

theorem build (h : Placement μ U P T) (hu : Tight U)
    (hd : ∀ p, ∃ K : ℕ, 1 ≤ K ∧ ∃ D : ℝ, 0 < D ∧ Decay μ p K D)
    (ht : ∀ m, (T m).Disk δ K) (hb : 0 < B)
    (hc : ∀ᶠ m in atTop, ((T m).zone.card:ℝ) + 1 ≤ B^m)
    (hw : Weights T v) (hf : Tube T s) (hr : CauchyRate T) (hs : |t| < s/2)
    {Ω : ℕ × ℕ → Type} [∀ m, MeasurableSpace (Ω m)] (e : ∀ m, Seed.Experiment A (Ω m))
    (he : Reports T (fun m => Experiment.reports (e m)) t) :
    ∃ q : Letters A, Represents (series T) q t ∧ Homogeneous q ∧
      Seed.Arrives (atTop.curry atTop) (fun m => (e m).law) q := by
  have : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := by
    refine ⟨fun h₀ => ?_⟩
    have hh : ∀ᶠ _ in (atTop : Filter ℕ).curry (atTop : Filter ℕ), False := by rw [h₀]; trivial
    exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec
  exact arrives e (hf.localSeries hr hs he) (precision hf hr ht hw).fast
    (h.smooth hu hd ht hb hc) (hf.bounded hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end

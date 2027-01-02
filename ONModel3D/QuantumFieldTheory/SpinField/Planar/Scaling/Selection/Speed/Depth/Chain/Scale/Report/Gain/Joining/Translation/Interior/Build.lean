module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Entrance

/-! The positive experiment arrives at a homogeneous seed using only central comparisons at fixed order and one real price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology
open Real (exp)
open Metric
open Finset hiding expect

variable {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A}
    {s t : ℝ} {P : ℕ → Test A → ℂ → ℂ}

open Meet.Restart (Tight)

variable [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {μ : FieldLaw 2} {U : Reader A} {Y : ℕ → Sensor (Field 2) A}
    {δ K B : ℝ} {v : A → ℂ → ℂ}

theorem Consistent.arrival (h : Consistent P T t) (hp : Guide P s) (hs : |t| < s/2)
    (hf : Placement μ U Y T) (hu : Tight U)
    (hd : ∀ p, ∃ K : ℕ, 1 ≤ K ∧ ∃ D : ℝ, 0 < D ∧ Decay μ p K D)
    (ht : ∀ m, (T m).Disk δ K) (hb : 0 < B)
    (hc : ∀ᶠ m in atTop, ((T m).zone.card:ℝ)+1 ≤ B^m) (hw : Weights T v)
    {Ω : ℕ × ℕ → Type} [∀ m, MeasurableSpace (Ω m)] (e : ∀ m, Seed.Experiment A (Ω m))
    (he : Reports T (fun m => Experiment.reports (e m)) t) :
    ∃ q : Letters A, Represents (central P) q t ∧ Homogeneous q ∧
      Seed.Arrives (atTop.curry atTop) (fun m => (e m).law) q := by
  have : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := by
    refine ⟨fun h₀ => ?_⟩
    have hh : ∀ᶠ _ in (atTop : Filter ℕ).curry (atTop : Filter ℕ), False := by rw [h₀]; trivial
    exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec
  exact arrives e (h.reports hp hs he) (h.precision hp ht hw).fast
    (hf.smooth hu hd ht hb hc) hp.bounded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior
end

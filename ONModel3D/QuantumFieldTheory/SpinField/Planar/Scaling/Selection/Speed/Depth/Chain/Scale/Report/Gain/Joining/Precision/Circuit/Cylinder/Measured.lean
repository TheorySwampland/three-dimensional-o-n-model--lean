module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Cylinder.Control

/-! Use the prescribed finite correction inside the very same normalized chart and pass to the limiting rule only after measuring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Cylinder

open Finset Filter Reference Carrier MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent group)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Calibration (Adjustment)
open Translation (Tilt Positive)
open scoped Classical Topology

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r M N : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {hc : Meet.Mixing.Interior K} {δ F H : ℝ} {R : Adjustment A E m r}
    {cap : Experiment.Capacity hc F δ H} {p : Law A}
    {ι : Type} {l : Filter ι}
    (e : Experiment.Installed cap R p β M l)

local notation "L" => (fun i => rule (e.series.interior i) 0)
open Reflect.Readout (expect)
open Translation (weight weighted weight_support)
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : Tilt (Word A m)} {s : ℝ} (J : Word A m → Law A)

open Precision.Chart (valuation represents exposed pull)

variable {V : Finset Site}
    {D : ↥V → Type} [∀ i, NormedAddCommGroup (D i)] [∀ i, NormedSpace ℝ (D i)]
    (O : ContinuousMultilinearMap ℝ D ℝ)
    (q : ∀ i, Word A m → D i) (G : ∀ i, A → D i)

theorem ratio (hp : Positive T s)
    (hr : represents O J q (fun i => Precision.Chart.price T s i.val) G)
    (hq : ∀ x : ↥V → Word A m, O (fun i => q i (x i)) = exposed T s V x)
    (h : box N ⊆ V) (g : Word A N → ℝ) :
    mean T s J g = valuation O G (pull h g) / valuation O G (fun _ => 1) := by
  rw [Chart.valuation_one O J q G hp hr hq,Chart.valuation_eq O J q G hp hr hq,
    mean,hp.mean,Translation.weighted]
  refine congrArg (· / _) (congrArg (Reflect.Readout.expect T.base) (funext fun w => ?_))
  rw [Pi.mul_apply,Chart.response_inside J h]

theorem measured {T : ι → Tilt (Word A m)} (hp : ∀ᶠ j in l, Positive (T j) s)
    (i : ℕ) (g : Word A N → ℝ) :
    ∃ x : ι → ℝ, Tendsto (fun j => chart (T j) s J id L i g - x j) l (𝓝 0) ∧
      ∀ j, Positive (T j) s → ∀ (V : Finset Site) (h : box (window m N i) ⊆ V)
        (D : ↥V → Type) [∀ z, NormedAddCommGroup (D z)] [∀ z, NormedSpace ℝ (D z)]
        (O : ContinuousMultilinearMap ℝ D ℝ)
        (q : ∀ z, Word A m → D z) (G : ∀ z, A → D z),
        represents O J q (fun z => Precision.Chart.price (T j) s z.val) G →
        (∀ v : ↥V → Word A m, O (fun z => q z (v z)) = exposed (T j) s V v) →
        x j = valuation O G (pull h (read (e.rules j) g i)) / valuation O G (fun _ => 1) :=
  ⟨_,close e J hp i g,fun _ hj _ h _ _ _ O q G hr hq => ratio J O q G hj hr hq h _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Cylinder
end

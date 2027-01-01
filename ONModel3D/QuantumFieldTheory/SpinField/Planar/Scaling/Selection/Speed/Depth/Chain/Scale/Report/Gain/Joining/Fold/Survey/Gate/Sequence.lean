module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Words

/-! The sensor law and the integrated products of finitely many tests use the same word convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open Frontier (Bounded reading moment)
open Precision.Portion (Moment)
open Growth.Private (Volume)
open Reference Reflect.Readout
open scoped Classical Topology

variable {A U I : Type} [Fintype A] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {v : Volume ν A U m} {n i : ℕ} {R : I → Set (QFTInfra.Foundation.Point 2)}
    {κ δ r : ℝ}

open Carrier
open Carrier.Contact (Words)
open Recovery.Letter (Word)
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : I → Finset Site} {g : I → (Site → A) → ℝ} {S : Finset Site}
    {Y : (Site → A) → ℝ} {q : Letters A} {p : ℕ → Letters A}

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem group (hf : ∀ i, Reads (T i) (g i)) (s : Finset I) :
    Reads (s.biUnion T) (reading s g) where
  support _ _ h := prod_congr rfl fun i hi =>
    (hf i).support fun j hj => h j (mem_biUnion.mpr ⟨i,hi,hj⟩)
  pos x := prod_nonneg fun i _ => (hf i).pos x
  unit x := prod_le_one₀ (fun i _ => (hf i).pos x) fun i _ => (hf i).unit x

theorem sequence (hw : Words atTop p q) (hf : Reads S Y) :
    Tendsto (fun i => expect (p i) Y) atTop (𝓝 (expect q Y)) := by
  obtain ⟨N,hN⟩ := (eventually_subset_box S).exists
  have he := hf.table hN
  simp_rw [← he.gross_eq]
  exact tendsto_finsetSum _ fun x _ => (hw _ x).mul_const _

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem at_trial (v : Volume ν A U m) (i : ℕ) {N : ℕ} {f : Word A N → ℝ}
    (hf : Represents f Y) :
    (∫ x, probe v i Y x ∂v.weight.law) =
      ∑ x, v.experiment.mass x * f ((box N).restrict (v.experiment.read i x)) := by
  refine ((display v.weight).law (fun x => Y (v.observe i x))).trans ?_
  exact sum_congr rfl fun x _ => congrArg (v.experiment.mass x * ·) (hf _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end

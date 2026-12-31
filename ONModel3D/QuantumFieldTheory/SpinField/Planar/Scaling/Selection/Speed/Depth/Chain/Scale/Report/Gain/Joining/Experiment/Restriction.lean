module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Shared

/-! The comparison on complete words gives every injected subword on the
same coupling, including the joint group of children of an offset cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (child grouped)
open Recovery.Separation.Transfer (Vanishes Square)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {X : Type} [MeasurableSpace X] {ρ : Measure X}
    {A : Type} [Fintype A] {I J : Type} [Fintype I] [Fintype J]

namespace Reading

omit [Fintype I] in
theorem sum {f : I → ℕ → X → ℝ} (S : Finset I) (h : ∀ i, Vanishes ρ (f i)) :
    Vanishes ρ (fun n x => ∑ i ∈ S, f i n x) := by
  induction S using Finset.induction_on with
  | empty => simp [Recovery.Separation.Transfer.Vanishes]
  | @insert i S hi ih =>
    simp_rw [sum_insert hi]
    exact (h i).add ih

variable [DecidableEq I] [DecidableEq J]

theorem restrict [IsProbabilityMeasure ρ]
    {f : ℕ → X → J → Law A} {g : X → J → Law A}
    (h : ∀ y, Square ρ (fun n x => (Law.array (f n x)).mass y)
      (fun x => (Law.array (g x)).mass y)) (e : I ↪ J) (z : I → A) :
    Vanishes ρ (fun n x => (Law.array (f n x ∘ e)).mass z - (Law.array (g x ∘ e)).mass z) := by
  have he (p : J → Law A) : (Law.array (p ∘ e)).mass z =
      ∑ y : J → A with y ∘ e = z, (Law.array p).mass y :=
    by simpa only [Meet.Prefix.collect,sum_filter] using (Precision.restrict_array p e z).symm
  simp_rw [he,← sum_sub_distrib]
  exact sum _ (fun y => (h y).vanishes)

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end

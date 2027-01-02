module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Calculus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Stage

/-! Restrict the actual sampled quantities and contact weights of the two repriced frames to each radial direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter Network Network.Flow
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Letter.Period.Magnetic (N)
open scoped Classical Topology NNReal

variable {V B κ : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : V → B} {F G : Frame κ} {T : Tuning κ} {c r u K : ℝ}
    {o : F.Tables} {g : G.Tables} {a : Wide}
    {x : B → Table.Map F.Tone} {y : B → Table.Map G.Tone}
    (e : ∀ w : B, Local.Repricing F G c a o g
      (fun t : ℝ => x (t • w)) (fun t : ℝ => y (t • w)))
    (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0)

include e hx in
theorem sampled {P : Type} [MeasurableSpace P] [DiscreteMeasurableSpace P]
    (δ : V → B) (S : F.Quantity o P) :
    Across δ (fun i => Transfer.RealArc.sampled S a (fun t : ℝ => x (t • δ i))) := by
  have hz : x 0 = F.slice o a.width := by simpa only [zero_smul] using (e 0).left
  let f := fun w => S.sampled a (F.put o a.width (x w))
  have hf : AnalyticAt ℝ f 0 := (S.analytic_sampled a).comp_of_eq
    ((Slot.put_analytic o a _).comp hx) (by rw [hz,F.put_slice])
  exact Across.line δ hf

include e hy in
theorem sample (δ : V → B) :
    Across δ (fun i => Transfer.RealArc.sample G g a (fun t : ℝ => y (t • δ i))) := by
  have hz : y 0 = G.slice g a.width := by simpa only [zero_smul] using (e 0).right
  let f := fun w => (G.read g id measurable_id).map (G.put g a.width (y w))
  have hf : AnalyticAt ℝ f 0 := (G.read g id measurable_id).analytic.comp_of_eq
    ((Slot.put_analytic g a _).comp hy) (by rw [hz,G.put_slice])
  exact (Across.line δ hf).linear (N.pre (Prod.mk a) measurable_prodMk_left)

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (Z : F.Solvable ι T d o W)
    {v : V → ℝ → Fin d → ℝ} (hv : Across δ v)

variable [Nonempty κ]

include hx hv in
theorem drive (j : Contact.Key G d) :
    Across δ (fun i => Contact.drive Z.motor (e (δ i)) (v i) j) :=
  (hv.proj j.2).smul (sampled e hx δ
    (Contact.coefficient Z.motor (Contact.move (e 0).ends j.1)))

include e hx hv in
theorem drift :
    Across δ (fun i => Transfer.RealArc.drift Z.motor a
      (fun t : ℝ => x (t • δ i)) (v i)) := by
  unfold Transfer.RealArc.drift
  refine Across.neg (Across.sum Finset.univ fun j _ => ?_)
  exact (hv.proj j).mul ((sampled e hx δ Z.motor.drift).linear (Table.eval j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end

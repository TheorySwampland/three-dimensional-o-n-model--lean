module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Action

/-! The physical velocity columns and the dual matrix of the resolved table have lifts on the original analytic parameter. -/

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

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (Z : F.Solvable ι T d o W)
    {v : V → ℝ → Fin d → ℝ} (hv : Across δ v)

open Transfer.RealArc (atoms dual localKernel shellKernel shrink shell)

include hx hv in
theorem column :
    Across δ (fun i => Transfer.RealArc.column (e (δ i)) Z (v i)) := by
  unfold Transfer.RealArc.column
  refine Across.pi fun k => Across.sum Finset.univ fun j _ => ?_
  exact (hv.proj j).mul ((sampled e hx δ (atoms Z)).linear
    (Table.eval (Transfer.RealArc.lift (e 0).ends k,j)))

include hx in
theorem matrix (δ : V → B) :
    Across δ (fun i => Transfer.RealArc.matrix (e (δ i)) Z) := by
  unfold Transfer.RealArc.matrix
  refine Across.pi fun k => ?_
  exact (sampled e hx δ (dual Z)).linear (Table.eval
    (Transfer.RealArc.lift (e 0).ends k.1,Transfer.RealArc.lift (e 0).ends k.2))

include hx hy hv in
theorem bulk (hc : 1 ≤ c) (K : ℝ) :
    Across δ (fun i => localKernel (e (δ i)) Z hc (v i) K) :=
  action T K a hc (sample e hy δ) (column e hx Z hv) (matrix e hx Z δ)
    (sampled e hx δ (shrink Z))

variable [Nonempty κ]

include hx hy hv in
theorem annulus (hK : 0 ≤ K) (hc : 1 ≤ c) :
    Across δ (fun i => shellKernel (e (δ i)) Z hK hc (v i)) :=
  halo T G hK c (sampled e hx δ (shell Z)) (bulk e hx hy Z hv hc K)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end

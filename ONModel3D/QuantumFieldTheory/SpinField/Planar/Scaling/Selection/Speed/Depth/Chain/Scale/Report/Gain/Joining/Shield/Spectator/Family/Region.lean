module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Row

/-! Give the actual bulk and shell readings with a single analytic lift for each concrete pair of ends. -/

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

open Transfer.RealArc (localKernel shellKernel)
open Seam (Represents)

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (Z : F.Solvable ι T d o W)
    {v : V → ℝ → Fin d → ℝ} (hv : Across δ v)

variable (h : Room.Ample G T K) (hs : Contact.Setup G T u) (hK : 0 ≤ K)
    (hc : 1 ≤ c) (b : Pair G) (l : Seam.Tip.Leg G b)

local notation "X" => fun i (t : ℝ) => x (t • δ i)
local notation "Y" => fun i (t : ℝ) => y (t • δ i)

include hx hy hv h hs hc in
theorem region :
    Realizes δ G u r a c (fun i => Seam.Actual.region a (X i) T b
      (Transfer.RealArc.column (e (δ i)) Z (v i)) (Transfer.RealArc.matrix (e (δ i)) Z)
      (Transfer.RealArc.sampled (Transfer.RealArc.shrink Z) a (X i)) o) := by
  let D := fun i t => Seam.Opposite.opposite G T b a c (Transfer.RealArc.sample G g a (Y i) t)
    (localKernel (e (δ i)) Z hc (v i) K t)
  refine ⟨D,opposite G T b a c (sample e hy δ) (bulk e hx hy Z hv hc K),
    fun i t => Seam.Opposite.law h hs hc a b _ _ _ _,fun i => ?_⟩
  unfold Represents
  filter_upwards [Transfer.RealArc.sample_value (e (δ i))] with t ht U p hw hm ha f W hf
  exact Seam.Opposite.read h hs hw hm ha b hc ht hf _ _ _

variable [Nonempty κ]

include hx hy hv h hs hc hK in
theorem contour :
    Realizes δ G u r a c (fun i => Seam.Actual.halo a (X i) T b l
      (Transfer.RealArc.column (e (δ i)) Z (v i)) (Transfer.RealArc.matrix (e (δ i)) Z)
      (Transfer.RealArc.sampled (Transfer.RealArc.shrink Z) a (X i))
      (Transfer.RealArc.sampled (Transfer.RealArc.shell Z) a (X i)) o) := by
  let D := fun i t => Seam.Tip.touched b l a c (Transfer.RealArc.sample G g a (Y i) t)
    (shellKernel (e (δ i)) Z hK hc (v i) t)
  refine ⟨D,touched b l a c (sample e hy δ) (annulus e hx hy Z hv hK hc),
    fun i t => Seam.Tip.touched_law hs b l c _ (Transfer.RealArc.shell_law (e (δ i)) Z hK hc
      (v i) h hs t),fun i => ?_⟩
  unfold Represents
  filter_upwards [Transfer.RealArc.sample_value (e (δ i))] with t ht U p hw hm ha f W hf
  have hi := (Seam.support hs.fit hw hm hs.templates b).2
  exact Seam.Tip.touched_value hs hw hm ha b l ht
    (Transfer.Shell.recover (p := Seam.Tip.location b l p) h hs hK hc hi
      (Seam.Tip.point b l p) ha ht hf _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end

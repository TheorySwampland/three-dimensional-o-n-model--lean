module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Link

/-! Add the endpoint corrections and the drift term to the actual exterior reading, then retain the true finite coupling coefficient. -/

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

variable [Nonempty κ]

include hx hy hv hs hc in
theorem endpoint (j : Contact.Key G d) :
    Realizes δ G u r a c (fun i => Seam.Actual.endpoint (e (δ i)) Z (v i) b l j) := by
  let D := fun i t => Seam.Tip.correction T j.1 c j.2 (Contact.drive Z.motor (e (δ i)) (v i) j t)
  refine ⟨fun i t => Seam.Tip.touched b l a c (Transfer.RealArc.sample G g a (Y i) t) (D i t),
    touched b l a c (sample e hy δ) (correction T j.1 c j.2 (drive e hx Z hv j)),
    fun i t => Seam.Tip.touched_law hs b l c _ (Seam.Tip.correction_law hs j.1 hc j.2 _),
    fun i => ?_⟩
  unfold Represents
  filter_upwards [Transfer.RealArc.sample_value (e (δ i))] with t ht U p hw hm ha f W hf
  have hi := (Seam.support hs.fit hw hm hs.templates b).2
  exact Seam.Tip.touched_value hs hw hm ha b l ht
    (Seam.Tip.correction_value (p := Seam.Tip.location b l p) hs hi (Seam.Tip.point b l p)
      j.1 hc j.2 _ hf)

include e hx hy hv hs in
theorem unit :
    Realizes δ G u r a c (fun i => Seam.Actual.unitTerm Z (v i) a (X i) b) :=
  (fixed e hy hs b δ).scale ((Across.const δ ((Motor.word G false b.2).size:ℝ)).mul
    (drift e hx Z hv))

include hx hv in
theorem link : Across δ (fun i => Seam.Actual.link (e (δ i)) Z (v i) b) := by
  unfold Seam.Actual.link
  refine Across.sum Finset.univ fun j _ => ?_
  exact (hv.proj j).mul ((sampled e hx δ Z.motor.linkRow).linear (Table.eval
    ((Transfer.RealArc.lift (e 0).ends b.1,Transfer.RealArc.lift (e 0).ends b.2),j)))

include hx hy hv hs h hK hc in
theorem outside :
    Realizes δ G u r a c (fun i => Seam.Actual.outside (e (δ i)) Z (v i) b) := by
  have hh (l : Seam.Tip.Leg G b) :=
    (contour (r := r) e hx hy Z hv h hs hK hc b l).add
      (Realizes.sum (L := fun j i => Seam.Actual.endpoint (e (δ i)) Z (v i) b l j)
        (endpoint e hx hy Z hv hs hc b l))
  exact ((region e hx hy Z hv h hs hc b).add (unit e hx hy Z hv hs b)).add (Realizes.sum hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end

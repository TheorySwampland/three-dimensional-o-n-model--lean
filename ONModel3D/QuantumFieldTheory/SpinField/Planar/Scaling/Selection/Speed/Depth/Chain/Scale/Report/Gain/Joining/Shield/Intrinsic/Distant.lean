module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Contact

/-! Combine the distant volume, its vacuum subtraction and each far template with their actual coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Proper Buffered Ample)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Diamond (Gate Branch Adjacent)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {w z : Flow.Family} {i j : Item} {n m : ℕ}
    {W : Values}
open QFTInfra.Foundation (Point)
open Room (Avoids)
variable [MeasurableSpace κ] {d : ℕ} {o : F.Tables} {M : Motor F T d o}
set_option maxHeartbeats 950000

open Flow.Joint.Density (paid)
open Room (Enclosure)

namespace Material

variable (H : Material M W) (hw : Enclosure F w q) (hz : Enclosure F z q)
    (he : nodes w = nodes z)
include H hw hz he

open Flow.Frame (shellsOnly measurable_shellsOnly)
open Room (same_weight)

local notation "V₀" => F.distantTerm T M.density M.density_weight M.far M.far_weight
local notation "B₀" => F.exterior T M.density M.density_weight (F.flat o) rfl
    shellsOnly measurable_shellsOnly Prod.snd measurable_snd 0 Weight.one

theorem distant (p : Fin d) (a : Option (Option (Fin F.ends.count))) :
    (V₀ a).form W ((w,q),p) = (V₀ a).form W ((z,q),p) := by
  have h₁ : |(1:ℝ)| ≤ F.bound := abs_one.trans_le H.ample.bounds.one
  have h₂ : |(-1:ℝ)| ≤ 1 := (abs_neg _).trans_le abs_one.le
  rcases a with _ | _ | b
  · rw [Frame.distantTerm]
    refine scale ?_ ?_ rfl (H.wrapped hw hz he p)
    · exact same_weight (F.hulledRow d) (m := fun _ => 1) (p := ((w,q),p)) h₁
    exact same_weight (F.hulledRow d) (m := fun _ => 1) (p := ((z,q),p)) h₁
  · rw [Frame.distantTerm]
    refine scale ?_ ?_ rfl ?_
    · exact H.ample.drop w q h₂
    · exact H.ample.drop z q h₂
    change W w * (B₀).form W ((w,q),p) = W z * (B₀).form W ((z,q),p)
    exact congrArg₂ (· * ·) (H.identical _ _ hw.proper hz.proper he) (H.bare w z q p)
  rw [Frame.distantTerm]
  refine scale ?_ ?_ rfl ?_
  · exact same_weight (F.hulledRow d) (m := fun _ => 1) (p := ((w,q),p)) h₁
  · exact same_weight (F.hulledRow d) (m := fun _ => 1) (p := ((z,q),p)) h₁
  exact congrArg (· * M.far.form W (b,p)) (H.swing hw hz he b)

theorem away (p : Fin d) :
    M.away.form W ((w,q),p) = M.away.form W ((z,q),p) := by
  change (∑ i, (V₀ i).form W ((w,q),p)) = ∑ i, (V₀ i).form W ((z,q),p)
  exact sum_congr rfl fun i _ => H.distant hw hz he p i

end Material

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end

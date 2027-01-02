module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Contact

/-! The complete near response, including both colors and every replacement template, on an unnumbered rooted diagram. -/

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

open Flow.Joint.Density (paid charged)
open Room (ClearAt same_weight)

omit [MeasurableSpace κ] in
theorem scale {P : Type} [MeasurableSpace P] {S : F.Quantity o P} {c : Weight P}
    {x : P → ℝ} {hx : Measurable x} {a b : P}
    (ha : Weight.Pays S.weight c x F.bound a) (hb : Weight.Pays S.weight c x F.bound b)
    (he : x a = x b) (hs : S.form W a = S.form W b) :
    (F.scale S c x hx).form W a = (F.scale S c x hx).form W b := by
  rw [Flow.Joint.Density.paid W _ _ _ _ _ ha,Flow.Joint.Density.paid W _ _ _ _ _ hb,he,hs]

namespace Material

variable [Fintype κ] [DiscreteMeasurableSpace κ] (H : Material M W)
    (hw : ClearAt F w q) (hz : ClearAt F z q) (he : nodes w = nodes z)
include H hw hz he

local notation "H₀" => F.halo T M.density M.density_weight M.zeroth M.zeroth_weight
local notation "K₀" => F.contactTerm T M.dual M.dual_weight H₀ M.near M.near_weight
  M.zeroth M.first M.zeroth_weight M.first_weight

theorem contact (b : Fin 2) (p : Fin d)
    (i : Option (Fin 2 ⊕ Fin F.ends.count)) :
    (K₀ i).form W ((w,q,b),p) = (K₀ i).form W ((z,q,b),p) := by
  have h₁ : |(1:ℝ)| ≤ F.bound := abs_one.trans_le H.ample.bounds.one
  have h₂ : |(-1:ℝ)| ≤ F.bound := (abs_neg _).trans_le h₁
  rcases i with _ | c | i
  · rw [Frame.contactTerm]
    refine scale ?_ ?_ rfl (H.halo hw hz he b p)
    · exact same_weight (F.rest d) (m := fun _ => 1) (p := ((w,q,b),p)) h₁
    exact same_weight (F.rest d) (m := fun _ => 1) (p := ((z,q,b),p)) h₁
  · rw [Frame.contactTerm]
    refine scale ?_ ?_ rfl ?_
    · exact same_weight (F.rest d) (m := fun _ => -1) (p := ((w,q,b),p)) h₂
    · exact same_weight (F.rest d) (m := fun _ => -1) (p := ((z,q,b),p)) h₂
    exact congrArg (· * M.near.form W (.inr c,b,p)) (H.husks hw hz he c)
  rw [Frame.contactTerm]
  refine scale ?_ ?_ rfl ?_
  · exact same_weight (F.rest d) (m := fun _ => 1) (p := ((w,q,b),p)) h₁
  · exact same_weight (F.rest d) (m := fun _ => 1) (p := ((z,q,b),p)) h₁
  exact congrArg (· * (charged M).form W (i,b,p)) (H.stems hw hz he b i)

theorem touch (b : Fin 2) (p : Fin d) :
    M.touch.form W ((w,q,b),p) = M.touch.form W ((z,q,b),p) := by
  change (∑ i, (K₀ i).form W ((w,q,b),p)) * M.soft.form W () =
    (∑ i, (K₀ i).form W ((z,q,b),p)) * M.soft.form W ()
  exact congrArg (· * M.soft.form W ()) (sum_congr rfl fun i _ => H.contact hw hz he b p i)

end Material

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end

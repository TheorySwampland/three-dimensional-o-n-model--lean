module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Region

/-! Compare the actual density integrals. Both the mass cutoff and the pointwise price are discharged using the geometric region estimates. -/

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
    {w z : Flow.Family} {i j : Item} {n m : ℕ} {g h : Gate F q}
    {W : Values}
open QFTInfra.Foundation (Point)
open Room (Avoids)
variable [MeasurableSpace κ] {d : ℕ} {o : F.Tables} {M : Motor F T d o}
set_option maxHeartbeats 950000

open Flow.Joint.Density (covered cover_form ChargedAt)

namespace Material

variable {P : Type} [MeasurableSpace P] (H : Material M W)
    (σ : P → Flow.Family) (hσ : Measurable σ)
    (Z : Set (P × Point 2)) (hZ : MeasurableSet Z)
    (τ : P → Flow.Family) (hτ : Measurable τ)
    {a b : P} (p : Fin d)

local notation "c" => F.diagram.pull τ hτ
local notation "B" => F.denseAt M.density M.density_weight T.fine σ hσ Z hZ
    (fun _ => 1) measurable_const (fun _ => one_pos) c

theorem average (hw : (σ a).1 ≠ 0)
    (hr : Room.Region F T F.bound (σ a) (τ a) {y | (a,y) ∈ Z} 1) :
    (B).form W (a,p) =
      ∫ y, F.grain T.fine σ Z ((a,p),y) *
        M.density.form W (σ a,F.around T.fine (σ a) y,p) := by
  have hg := (hr.mass hw).fair (σ := σ) (Z := Z) (p := a) (f := fun _ => 1) p
  refine (Symbol.average_form (Flow.Joint.Density.covered M.density T.fine σ hσ c)
    ((F.diagram.pull τ hτ).pull Prod.fst measurable_fst) rfl
    (F.measurable_grain T.fine hσ hZ) (measurable_const : Measurable (fun _ : P × Fin d => (1:ℝ)))
    (fun _ => one_pos) F.bound_nonneg W hg).trans ?_
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : (a,y) ∈ Z
  · have hc : ChargedAt F T.fine σ c a y := hr.price hw y hy
    exact congrArg (_ * ·) ((Flow.Joint.Density.cover_form M.density M.density_weight T.fine σ hσ c a y p W).trans
      (ite_eq_left hc))
  have hz : F.grain T.fine σ Z ((a,p),y) = 0 := Set.indicator_of_notMem hy _
  rw [hz,zero_mul,zero_mul]

include H

theorem dense (he : nodes (σ a) = nodes (σ b)) (hw : (σ a).1 ≠ 0)
    (ha : Room.Region F T F.bound (σ a) (τ a) {y | (a,y) ∈ Z} 1)
    (hb : Room.Region F T F.bound (σ b) (τ b) {y | (b,y) ∈ Z} 1)
    (hz : ∀ y, (a,y) ∈ Z ↔ (b,y) ∈ Z) (hv : ∀ y, (a,y) ∈ Z → Avoids F T (σ a) y) :
    (B).form W (a,p) = (B).form W (b,p) := by
  rw [average σ hσ Z hZ τ hτ p hw ha,average σ hσ Z hZ τ hτ p (populated he hw) hb]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : (a,y) ∈ Z
  · have hs := H.point _ _ ha.proper hb.proper he y (hv y hy) p
    rw [hs]
    simp only [Frame.grain,Set.indicator_of_mem hy,Set.indicator_of_mem ((hz y).mp hy),
      around F T.fine he y]
  simp only [Frame.grain,Set.indicator_of_notMem hy,Set.indicator_of_notMem (mt (hz y).mpr hy),
    zero_mul]

end Material

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end

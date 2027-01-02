module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Nest

/-! A single initial word in the large chart projects to the same placed word on the selected register. This transport holds for every order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)

variable {κ : Type} {F : Frame κ} {η θ a b : Wide} {B : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t L δ δ₀ c₀ : ℝ} {U : Finset Site}
    (ha : η.val < a.val) (hab : a.val < b.val) (hb : b.val < θ.val)

variable {Ω J V : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype V] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → J → Law V}
    {q : Law (J → V)} {g : (J → V) → ℝ}
open Route.Trace (nest measurable_nest)
variable {X Y W : Finset Site} {K₀ : ℝ}
    (hx : X ⊆ Z₀.zone) (hy : Y ⊆ X)
    (D : Record F (State I Z F u r X) b θ K₀ W)
    (s : Scope ((record P).tighten (ha.trans hab) hb) D tracked tracked (nest hx) X)
    (hd : D.closed)

include s hd hy in
omit [Fintype A] [Nonempty A] in
theorem assigned_row (w : ↥Y → A) (n : ℕ) :
    assignedRow Z₀ b₀ z P ha hab hb X Y w n =
      N.reindex (nest hx) (measurable_nest hx)
        (D.activation (singleRow b₀ I z X Y w) tracked measurable_tracked X n) := by
  refine s.project (x := singleRow b₀ I z Z₀.zone Y w) ?_
    (narrower (Route.Trace.closed P) (ha.trans hab) hb) hd
    measurable_tracked measurable_tracked n
  intro l f _
  rw [singleRow,singleRow]
  split
  · rw [push_source b₀ I z (measurable_nest hx) hx
      (fun _ hY w => nest_word I z hx hY w) hy,N.eval_reindex]
  rw [map_zero,map_zero,_root_.zero_apply,_root_.zero_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

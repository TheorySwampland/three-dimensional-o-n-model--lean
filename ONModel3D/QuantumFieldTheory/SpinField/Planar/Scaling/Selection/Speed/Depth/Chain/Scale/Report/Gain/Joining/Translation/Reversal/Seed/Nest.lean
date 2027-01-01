module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Nest

/-! The physical embedding retains the initial label, the chosen sites and every occupied point. It transports the reverse activation at each order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked)
open Shield.Zoom (Columns)
open Translation (Tilt)

variable {κ : Type} {F : Frame κ} {η θ a : Wide} {u r C : ℝ}
    {A Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    (T : Tilt A) (b₀ : Columns A F u r θ) (I : Type) (z : Z)
    {X U V Y : Finset Site} {t : ℝ} {l : ℕ}
open Route.Trace (nest measurable_nest)
variable [Fintype I] [DecidableEq I] [Fintype Z] {B K K₀ : ℝ} {W : Finset Site}
    (P : Kernels I Z F u r T.zone η θ B C K)
    (R : Reading (Label.State I Z F u r T.zone))
    (ha : η.val < a.val) (hb : a.val < θ.val)
    (hx : X ⊆ T.zone) (D : Record F (State I Z F u r X) a θ K₀ W)
    (s : Scope ((record P).tighten ha hb) D tracked tracked (nest hx) X)
    (hd : D.closed) (hu : U ⊆ T.zone)

omit [Fintype I] [DecidableEq I] [Fintype Z] in
theorem nest_word (h : X ⊆ V) (hy : Y ⊆ X) (w : Acceleration.Support.Fiber F u r Y) :
    nest h (Columns.marked I z hy w) = Columns.marked I z (hy.trans h) w := by
  simp only [nest,Columns.marked,Route.Trace.enlarge,inter_eq_left.mpr hy]

include s hd hu in
theorem nest_activation (t : ℝ) (n : ℕ) :
    ((record P).tighten ha hb).activation (atoms T 1 U (spread T (b₀.source I z T.zone)) t)
      tracked measurable_tracked X n =
      N.reindex (nest hx) (measurable_nest hx)
        (D.activation (localAtoms b₀ I z X (wordSlope T t) U)
          tracked measurable_tracked X n) :=
  transfer_active T b₀ I z hx (fun _ hy w => nest_word I z hx hy w) P ha hb D s hd hu t n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

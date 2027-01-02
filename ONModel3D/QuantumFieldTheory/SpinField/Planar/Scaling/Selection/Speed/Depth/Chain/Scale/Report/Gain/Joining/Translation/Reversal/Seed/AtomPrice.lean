module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.SourcePrice

/-! The full actual word sum may be priced at the smaller common activation width before taking the same order of the insertion history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow MeasureTheory
open scoped Classical
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start (drop)
open Route.Trace (State Kernels record tracked measurable_tracked)
open Shield.Zoom (Columns)
open Translation (Tilt)
variable {κ : Type} {F : Frame κ} {η θ χ b : Wide} {B C K : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r : ℝ} {X Y : Finset Site}
    (b₀ : Columns A F u r χ) (b₁ : Columns A F u r θ)
    (z : Z) (hw : θ.val ≤ χ.val)
    (hl : ∀ w, b₁.column w = drop F (r/2) r {0} hw (b₀.column w))
set_option maxHeartbeats 800000

variable (T : Tilt A) (P : Kernels I Z F u r T.zone η χ B C K)
    (ha : η.val < b.val) (hb : b.val < χ.val)

include hl in
theorem atom_sum_price (U : Finset Site) (t : ℝ) (n : ℕ) :
    ((record P).tighten ha hb).lower hw
      (atoms T 1 U (spread T (b₀.source I z T.zone)) t n) =
        atoms T 1 U (spread T (b₁.source I z T.zone)) t n := by
  simp only [atoms,spread,map_sum,map_smul]
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun w _ => ?_
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun p _ => ?_)
  by_cases hp : fillWord T Y p = w
  · rw [ite_eq_left hp,ite_eq_left hp,source_price b₀ b₁ z hw hl P ha hb]
  rw [ite_eq_right hp,ite_eq_right hp,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

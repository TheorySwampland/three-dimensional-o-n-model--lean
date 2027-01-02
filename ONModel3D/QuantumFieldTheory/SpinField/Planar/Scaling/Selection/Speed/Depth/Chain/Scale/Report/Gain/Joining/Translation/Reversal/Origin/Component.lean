module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Domain

/-! Absolute convergence is preserved by the projection to exactly the required set of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : ∀ Y : Finset Site, Bare F u r Y η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)

open Activation.Route.Trace (Quiet)
variable {K C L : ℝ}


def activeRows (Y : Finset Site) (c : ↥Y → A) (n : ℕ) :=
  Seed.project F u r Y (localRows D S v J U W t Y c n)

omit [Fintype A] in
theorem active_rows
    (h : Summable fun n => ‖t^n • localRows D S v J U W t X c n‖) :
    Summable fun n => ‖t^n • activeRows D S v J U W t X c n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [activeRows,← map_smul]
  exact ((Seed.project F u r X).le_of_opNorm_le Seed.project_bound _).trans_eq (one_mul _)

omit [Fintype A] in
theorem active_sum (ht : t ≠ 0)
    (h : Summable fun n => ‖t^n • localRows D S v J U W t X c n‖) :
    HasSum (fun n => t^n • activeRows D S v J U W t X c n)
      (Seed.activity (D X) S J U W t v c) := by
  rw [labelled_activity (D X) S v J U W t c ht]
  exact (active_rows D S v J U W t c h).of_norm.hasSum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

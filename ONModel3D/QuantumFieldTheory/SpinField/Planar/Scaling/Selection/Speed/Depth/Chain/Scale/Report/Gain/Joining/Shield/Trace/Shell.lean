module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Normalization

/-! The shell, unit and seam kernels agree through the chart inclusions at every Taylor index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open scoped Classical

variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}

open Network.Flow.Room
open Acceleration.Start Acceleration.Start.Transfer
open Acceleration.Start.Contact (cell cell_inside leg)
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {hv : X ⊆ V} {hw : X ⊆ W}

open scoped NNReal

variable {m : ℕ} {t : ℝ} {s : ℝ≥0}
    (hp : 0 < F.protect) (hr : 0 < r) (cv : Collar u r X V) (cw : Collar u r X W)

include hp hr cv cw

theorem across_shell {L : ℝ → Shell.Operator}
    (e : Shell.Expansion L K s t) (hs : 0 < s) (h : ∀ x, Shell.Law F u r η (L x))
    (hθ : η.val < θ.val) (hK : 1 ≤ K) :
    Aligned hv hw (Shell.bare e hs h hθ hK V) (Shell.bare e hs h hθ hK W) := by
  intro a ha _ j w f g he
  rw [Shell.kernel_eval e hs h hθ hK ha,Shell.kernel_eval e hs h hθ hK ha]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : IsPoint w.val i
  · have hiv : IsPoint (enlarge hv w).val i := hi
    have hiw : IsPoint (enlarge hw w).val i := hi
    rw [ite_eq_left hiv,ite_eq_left hiw]
    exact mul_left_cancel₀ (Slot.price_pos ..).ne'
      ((Shell.law_coeff e hs h j).agree w.property hi ha ha _ _
        (he.test (Shell.mark_mem (enlarge hv w) hi) (Shell.mark_mem (enlarge hw w) hi)
          (leg_eq hp hr cv cw hv hw w hi) a))
  have hiv : ¬IsPoint (enlarge hv w).val i := hi
  have hiw : ¬IsPoint (enlarge hw w).val i := hi
  rw [ite_eq_right hiv,ite_eq_right hiw]

theorem across_seam {L : ℝ → Seam.Operator}
    (e : Seam.Expansion L K s t) (hs : 0 < s) (h : ∀ x, Seam.Law F u r η (L x))
    (hθ : η.val < θ.val) (hK : 1 ≤ K) :
    Aligned hv hw (Seam.bare e hs h hθ hK V) (Seam.bare e hs h hθ hK W) := by
  intro a ha _ j w f g he
  rw [Seam.kernel_eval e hs h hθ hK ha,Seam.kernel_eval e hs h hθ hK ha]
  refine sum_congr rfl fun i hi => ?_
  have hh := mem_markSet.mp hi
  exact mul_left_cancel₀ (Slot.price_pos ..).ne'
    ((Seam.law_coeff e hs h j).agree w.property hh ha ha _ _
      (he.test (Seam.mark_mem (enlarge hv w) hh) (Seam.mark_mem (enlarge hw w) hh)
        (mark_eq hp hr cv cw hv hw w hh) a))

theorem across_drift {L : ℝ → ℝ} (e : VectorSeries.Series L K s t)
    (hθ : η.val < θ.val) (hK : 1 ≤ K) :
    Aligned hv hw (Drift.bare F u r V e hθ hK) (Drift.bare F u r W e hθ hK) := by
  intro a _ _ j w f g he
  change N.eval _ ((Drift.point F u r V (e.bound j)).row.run _) _ =
    N.eval _ ((Drift.point F u r W (e.bound j)).row.run _) _
  rw [Drift.point_eval,Drift.point_eval]
  rw [Drift.sum,Drift.sum]
  refine congrArg (e.z j * ·) (sum_congr rfl fun i _ => ?_)
  by_cases hi : IsPoint w.val i
  · have hiv : IsPoint (enlarge hv w).val i := hi
    have hiw : IsPoint (enlarge hw w).val i := hi
    rw [ite_eq_left hiv,ite_eq_left hiw]
    exact he.at_site (Shell.mark_mem (enlarge hv w) hi) (Shell.mark_mem (enlarge hw w) hi)
      (leg_eq hp hr cv cw hv hw w hi) w
  have hiv : ¬IsPoint (enlarge hv w).val i := hi
  have hiw : ¬IsPoint (enlarge hw w).val i := hi
  rw [ite_eq_right hiv,ite_eq_right hiw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end

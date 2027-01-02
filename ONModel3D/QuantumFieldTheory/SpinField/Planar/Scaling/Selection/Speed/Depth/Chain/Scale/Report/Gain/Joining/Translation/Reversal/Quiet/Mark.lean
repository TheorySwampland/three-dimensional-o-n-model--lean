module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Ignore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Shell

/-! The shell and seam laws test only diagrams on the old carrier. This extends to the adjusted width used on a formal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark valid)
open scoped Classical
variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}
open Network.Flow.Room
open Acceleration.Start Acceleration.Start.Transfer
open Acceleration.Start.Contact (Setup result)
open Acceleration.Start.Local.Row (testAt testAt_apply depth)
variable {hv : X ⊆ V} {hw : X ⊆ W}
    {f : Table.Map (Site × Fiber F u r V)} {g : Table.Map (Site × Fiber F u r W)}
    {T : Tuning κ} {c t : ℝ} {l : ℕ}
open scoped NNReal
variable {s : ℝ≥0}

theorem retain_shell {L : ℝ → Shell.Operator}
    (e : Shell.Expansion L K s t) (hs : 0 < s) (h : ∀ x, Shell.Law F u r η (L x))
    (hθ : η.val < θ.val) (hK : 1 ≤ K) :
    Retains hv hw (Shell.bare e hs h hθ hK V) (Shell.bare e hs h hθ hK W) := by
  intro a j w f g he
  let P := Shell.law_coeff e hs h j
  rw [show N.eval _ ((Shell.bare e hs h hθ hK V).run a j (enlarge hv w)) f =
    _ from (Shell.point P (e.bound j) a V).eval_all (enlarge hv w) f]
  rw [show N.eval _ ((Shell.bare e hs h hθ hK W).run a j (enlarge hw w)) g =
    _ from (Shell.point P (e.bound j) a W).eval_all (enlarge hw w) g]
  refine sum_congr rfl fun i _ => ?_
  rw [Contact.PointRow.step,Contact.PointRow.step]
  by_cases hi : IsPoint w.val i
  · have hiv : IsPoint (enlarge hv w).val i := hi
    have hiw : IsPoint (enlarge hw w).val i := hi
    rw [ite_eq_left hiv,ite_eq_left hiw]
    exact mul_left_cancel₀ (Slot.price_pos ..).ne'
      (P.agree w.property hi (Shell.adjust_le η a) (Shell.adjust_le η a) _ _
        (he.test (Shell.mark i (enlarge hv w)) (Shell.mark i (enlarge hw w)) _))
  have hiv : ¬IsPoint (enlarge hv w).val i := hi
  have hiw : ¬IsPoint (enlarge hw w).val i := hi
  rw [ite_eq_right hiv,ite_eq_right hiw,map_zero,_root_.zero_apply,map_zero,_root_.zero_apply]

theorem retain_seam {L : ℝ → Seam.Operator}
    (e : Seam.Expansion L K s t) (hs : 0 < s) (h : ∀ x, Seam.Law F u r η (L x))
    (hθ : η.val < θ.val) (hK : 1 ≤ K) :
    Retains hv hw (Seam.bare e hs h hθ hK V) (Seam.bare e hs h hθ hK W) := by
  intro a j w f g he
  let P := Seam.law_coeff e hs h j
  change N.eval _ (Seam.total P (Shell.adjust η a) (enlarge hv w)) f =
    N.eval _ (Seam.total P (Shell.adjust η a) (enlarge hw w)) g
  rw [Seam.total_eval,Seam.total_eval]
  refine sum_congr rfl fun i hi => ?_
  exact mul_left_cancel₀ (Slot.price_pos ..).ne'
    (P.agree w.property (mem_markSet.mp hi) (Shell.adjust_le η a) (Shell.adjust_le η a) _ _
      (he.test (Seam.mark i (enlarge hv w)) (Seam.mark i (enlarge hw w)) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Token
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Slide

/-! Translation commutes with both the support deposit
and the change of exponential prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}
open Letter.Period.Magnetic.Placement (translate translate_price center_shift last_shift
  first_shift hole_shift measurable_translate stack empty)
open Critical (Spacing)
variable {z : Site}
open Support (Carrier Fiber Space displace slide)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η θ : Wide} {B : ℝ} {k l m : ℕ} {X' Y' : Finset Site}

open Letter.Period.Magnetic.Placement (marks_shift)

theorem relay_deposit (e : Register.shift z X = Y) (e' : Register.shift z X' = Y')
    (h : X' ⊆ X) (h' : Y' ⊆ Y) (μ : Space F u r X') :
    relay e (deposit F u r h μ) = deposit F u r h' (displace e' μ) := by
  subst Y Y'
  apply N.ext
  intro f
  simp only [relay,deposit,displace,N.eval_reindex]
  exact congrArg (N.eval _ μ) (Table.ext fun _ => rfl)

theorem size_translate (b : Point 2) (F : Frame κ) (w : Flow.Family) :
    Slot.size F (translate b w) = Slot.size F w := by
  simp only [Slot.size,Letter.Period.Magnetic.Placement.translate,count,gaps,
    Function.comp_apply,marks_shift,first_shift,center_shift,Volume.omega_translate]
  rfl

theorem damp_translate (b : Point 2) (F : Frame κ) (d : ℝ) (w : Flow.Family) :
    damp F d (translate b w) = damp F d w := by
  rw [damp,damp,size_translate]

theorem drop_displace (e : Register.shift z X = Y) (h : η.val ≤ θ.val) (μ : Space F u r X) :
    drop F u r Y h (displace e μ) = displace e (drop F u r X h μ) := by
  apply N.ext
  intro f
  simp only [drop,displace,N.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pull_apply,N.pull_apply,N.pre_apply]
  exact congrArg (fun d => d * f (slide e w)) (damp_translate _ _ _ _)

theorem shift_size (e : Register.shift z X = Y) : X.card = Y.card :=
  (Register.shift_card z X).symm.trans (congrArg Finset.card e)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transition

/-! Equivariance is required only of the local kernel at
the price and raw order of one insertion. -/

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
namespace Insertion

variable {e : Register.shift z X = Y} {D : Insertion F u r X η θ B} {E : Insertion F u r Y η θ B}

def Covariant (e : Register.shift z X = Y) (D : Insertion F u r X η θ B) (E : Insertion F u r Y η θ B) :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i w,
    E.run a i (carry e w) = relay e (D.run a i w)

theorem pass_slide (e : Register.shift z X = Y) (D : Insertion F u r X η θ B)
    (E : Insertion F u r Y η θ B) (n : ℕ) (μ : N (Token F u r X)) :
    E.pass n (relay e μ) = relay e (D.pass n μ) := by
  apply N.ext
  intro f
  simp only [pass,relay,N.eval_push,N.eval_reindex]
  refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pull_apply,N.pull_apply,N.pre_apply]
  exact congrArg (fun d => d * f (carry e w)) (damp_translate _ _ _ _)

theorem Covariant.channel_slide (h : Covariant e D E) (hx : X.card ≤ n) (hy : Y.card ≤ n)
    (hk : k < n) (i : ℕ) (μ : N (Token F u r X)) :
    (E.channel hy hk i).push (relay e μ) = relay e ((D.channel hx hk i).push μ) := by
  apply N.ext
  intro f
  simp only [Channel.push_eval,relay,N.eval_reindex]
  refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
  rw [N.pre_apply]
  let a := width D.room n (k+1)
  let d := (θ.val-η.val)/(n:ℝ)
  change N.eval _ (damp F d (translate (r • embed z) (chart w).val) • E.run a i (carry e w)) f =
    N.eval _ (damp F d (chart w).val • D.run a i w) (N.pre (carry e) (measurable_carry e) f)
  rw [damp_translate,h a (width_lower ..) (width_upper ..),← map_smul]
  rfl

end Insertion


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Section

/-! Integrate the arriving letter into a bounded table with both the old diagram and the current width as free variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Start (damp damp_bound price_damp)
open Acceleration.Support (Carrier Fiber Space joined)
open scoped Classical Topology NNReal

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X : Finset Site}
    {i : Site} {a a' θ χ : Wide} {w z : Flow.Family} {first : Bool}

abbrev Joint (F : Frame κ) (v r : ℝ) (i : Site) := Words × Fiber F v r {i}

def paste (F : Frame κ) (v r : ℝ) (i : Site) (first : Bool) (χ : Wide) :
    Map (Joint F v r i) Flow.Family :=
  N.pull (fun p => blend first p.1.2 p.2.val)
    (fun p => fraction F first χ p.1.1 p.1.2 p.2.val)
    ((measurable_blend first).comp
      (measurable_fst.snd.prodMk (measurable_subtypeVal.comp measurable_snd)))
    (fraction_measurable F first χ measurable_fst.fst measurable_fst.snd
      (measurable_subtypeVal.comp measurable_snd))
    zero_le_one (fun _ => fraction_bound ..)

theorem paste_normal : Normal (paste F v r i first χ) :=
  normal_pull _ _ _ _

theorem paste_norm : ‖paste F v r i first χ‖ ≤ 1 := N.norm_pull_le ..

def adjoint (first : Bool) (χ : Wide) (m : Space F v r {i}) : Map Words Flow.Family :=
  (N.average m).comp (paste F v r i first χ)

theorem adjoint_normal (m : Space F v r {i}) : Normal (adjoint first χ m) := by
  refine Normal.comp ?_ paste_normal
  exact fun x => N.normal_average m (N.dirac x)

theorem adjoint_norm (first : Bool) (χ : Wide) (m : Space F v r {i}) :
    ‖adjoint first χ m‖ ≤ ‖m‖ := by
  refine ((N.average m).opNorm_comp_le _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) paste_norm).trans (N.norm_average_le ..)

def attach (F : Frame κ) (v r : ℝ) (i : Site) (first : Bool) (χ : Wide) :
    Space F v r {i} →L[ℝ] Map Words Flow.Family :=
  LinearMap.mkContinuous
    { toFun := adjoint first χ
      map_add' := fun μ ν => ContinuousLinearMap.ext fun f => Table.ext fun p =>
        map_add ((N.eval (Fiber F v r {i})).flip (N.slice p (paste F v r i first χ f))) μ ν
      map_smul' := fun c μ => ContinuousLinearMap.ext fun f => Table.ext fun p =>
        map_smul ((N.eval (Fiber F v r {i})).flip (N.slice p (paste F v r i first χ f))) c μ }
    1 (fun m => (adjoint_norm _ _ m).trans_eq (one_mul _).symm)

theorem attach_norm : ‖attach F v r i first χ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun m =>
    (adjoint_norm first χ m).trans_eq (one_mul _).symm

theorem attach_normal (m : Space F v r {i}) : Normal (attach F v r i first χ m) :=
  adjoint_normal m

theorem attach_value (m : Space F v r {i}) (f : Table.Map Flow.Family) (p : Words) :
    attach F v r i first χ m f p =
      N.eval _ m (N.slice p (paste F v r i first χ f)) := rfl

theorem paste_at (f : Table.Map Flow.Family) (z : Fiber F v r {i}) :
    N.slice (a,w) (paste F v r i first χ f) z =
      fraction F first χ a w z.val * f (blend first w z.val) := by
  rw [N.slice_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Support

/-! A fixed support projection is equivalent to annihilating every test off
the support. This permits simultaneous localization at two mesh scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

open Spherical.Projection

theorem pull_push {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (w : X → ℝ) (hf : Measurable f) (hw : Measurable w)
    {D : ℝ} (hd : 0 ≤ D) (h : ∀ x, |w x| ≤ D) :
    Pulls (N.push f w hf hw hd h) :=
  fun T => ⟨N.pull f w hf hw hd h T,fun _ => rfl⟩

theorem Carried.equal {P : Graph → Prop} {v : N Graph} (hv : Carried P v)
    (M : Model F) (s : ℝ) {f g : N Graph → N Graph} (hf : Pulls f) (hg : Pulls g)
    (h : ∀ x, P x → f (M.raw s x) = g (M.raw s x)) : f v = g v := by
  apply N.ext
  intro T
  exact hv.exchange M s (hf T) (hg T) fun x hx =>
    congrArg (fun w => N.eval _ w T) (h x hx)

variable {I : Type} {u : I → Atlas.Space} {S : Finset I}
    {P : Graph → Prop} {v : N Graph}

theorem pull_forget (M : Model F) (u : I → Atlas.Space) (s : ℝ) (S : Finset I) :
    Pulls (M.forget u s S) :=
  fun T => ⟨N.pre Subtype.val measurable_subtypeVal T,fun _ => rfl⟩

theorem pull_restrict (M : Model F) (u : I → Atlas.Space) (s : ℝ) (S : Finset I) :
    Pulls (M.restrict u s S) := by
  unfold Model.restrict
  apply pull_push

theorem pull_project (M : Model F) (u : I → Atlas.Space) (s : ℝ) (S : Finset I) :
    Pulls (Reflected.project M u s S) :=
  (pull_forget M u s S).comp (pull_restrict M u s S)

theorem Carried.fixed (hv : Carried (M.Valid u s S) v) :
    Reflected.project M u s S v = v :=
  hv.equal M s (pull_project M u s S) identity fun _ hg => Reflected.project_raw hg

theorem Carried.of_fixed (h : Reflected.project M u s S v = v) :
    Carried (M.Valid u s S) v := by
  rw [← h]
  exact Carried.forget M u s S _

theorem Carried.inter (h : Carried P v) (hv : Carried (M.Valid u s S) v) :
    Carried (fun g => P g ∧ M.Valid u s S g) v := by
  rw [← hv.fixed]
  refine h.push M s (pull_project M u s S) fun g hg => ?_
  by_cases he : M.Valid u s S g
  · rw [Reflected.project_raw he]
    exact Carried.raw M s ⟨hg,he⟩
  rw [Reflected.project,ContinuousLinearMap.comp_apply,Model.raw,Model.restrict,map_smul,
    N.push_dirac,Set.indicator_of_notMem (show g ∉ {g | M.Valid u s S g} from he),
    zero_smul,smul_zero,map_zero]
  exact Carried.zero _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Product

/-! Transport a protected configuration under an integer
translation of its whole support. Allow equalities of target
supports to be supplied separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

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
open Register (add_mem)
variable {z : Site}

theorem shift_zero (X : Finset Site) : Register.shift 0 X = X := by
  ext x
  simpa only [zero_add] using (add_mem (z := 0) (X := X) (x := x))

theorem shift_one (z x : Site) : Register.shift z {x} = {z+x} := by
  ext y
  simp only [Register.mem_shift,Finset.mem_singleton,exists_eq_left]
  exact eq_comm

def slide (e : Register.shift z X = Y) (w : Fiber F u r X) : Fiber F u r Y := by
  let b := r • embed z
  refine ⟨translate b w.val,?_,?_,?_⟩
  · intro i j hij
    change Free F.protect F.ratio.val (Letter.Period.Magnetic.Placement.shift b (w.val.2 i))
      (Letter.Period.Magnetic.Placement.shift b (w.val.2 j))
    simpa only [Free,Apart,Within,center_shift,last_shift,hole_shift,add_sub_add_right_eq_sub]
      using w.property.1 hij
  · intro i
    change F.period ^ F.octave (Letter.Period.Magnetic.Placement.shift b (w.val.2 i)).first =
      (Letter.Period.Magnetic.Placement.shift b (w.val.2 i)).first
    rw [first_shift]
    exact w.property.2.1 i
  · intro i
    obtain ⟨x,hx,hw⟩ := w.property.2.2 i
    refine ⟨z+x,e ▸ add_mem.mpr hx,?_⟩
    change ‖(Letter.Period.Magnetic.Placement.shift b (w.val.2 i)).center - r • embed (z+x)‖ +
      F.protect * (Letter.Period.Magnetic.Placement.shift b (w.val.2 i)).last F.ratio.val < u
    rw [center_shift,last_shift,map_add,smul_add,add_comm (r • embed z),add_sub_add_right_eq_sub]
    exact hw

theorem measurable_slide (e : Register.shift z X = Y) :
    Measurable (slide (F := F) (u := u) (r := r) e) :=
  ((measurable_translate _).comp measurable_subtypeVal).subtype_mk

theorem slide_unit (e : Register.shift z X = Y) : slide e (unit F u r X) = unit F u r Y := by
  apply Subtype.ext
  refine congrArg (fun f => (⟨0,f⟩ : Flow.Family)) ?_
  exact funext fun i => Fin.elim0 i

def displace (e : Register.shift z X = Y) : Space F u r X →L[ℝ] Space F u r Y :=
  N.reindex (slide e) (measurable_slide e)

theorem displace_zero (μ : Space F u r X) : displace (shift_zero X) μ = μ := by
  apply N.ext
  intro f
  rw [displace,N.eval_reindex]
  refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
  rw [N.pre_apply]
  apply congrArg f
  apply Subtype.ext
  refine congrArg (fun t => (⟨w.val.1,t⟩ : Flow.Family)) ?_
  funext i
  change Letter.Period.Magnetic.Placement.shift (r • embed (0:Site)) (w.val.2 i) = w.val.2 i
  cases w.val.2 i <;> simp [Letter.Period.Magnetic.Placement.shift]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end

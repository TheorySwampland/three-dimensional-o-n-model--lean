module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Exchange

/-! A readout can include the already known part of the record.
Choose canonical representatives for the discrete classes, and
copy the pinned spins verbatim. All operations are measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {D F : Evidence W} {w v : Weight Λ W}
    {x y : Pattern 2 Λ × W}

namespace Evidence

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem represent (D : Evidence W) :
    ∃ r : W → W, (∀ w, D.code w (r w)) ∧ ∀ a b, D.code a b → r a = r b := by
  let q := fun w => {u : W | D.code w u}
  have h : ∀ s : Set W, s.Nonempty → ∃ w, w ∈ s := fun _ h => h
  let r := fun s hs => (h s hs).choose
  have hr := fun s hs => (h s hs).choose_spec
  have hn (w) : (q w).Nonempty := ⟨w,D.equiv.refl _⟩
  refine ⟨fun w => r (q w) (hn w),fun w => hr (q w) (hn w),?_⟩
  intro a b hab
  have he : q a = q b := Set.ext fun _ =>
    ⟨fun h => D.equiv.trans (D.equiv.symm hab) h,fun h => D.equiv.trans hab h⟩
  exact congrArg (fun s : {s : Set W // s.Nonempty} => r s.val s.property)
    (show (⟨q a,hn a⟩ : {s : Set W // s.Nonempty}) = ⟨q b,hn b⟩ from Subtype.ext he)

def representative (D : Evidence W) (x : Draw Λ W) : Draw Λ W :=
  ((pin D.pins x (fun i => Stress.Fixed.exterior 0 i.val,x.2)).1,D.represent.choose x.2)

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem kept (D : Evidence W) (x : Draw Λ W) : D.same x (D.representative x) :=
  ⟨fun i hi => by simp [representative,pin,hi],D.represent.choose_spec.1 x.2⟩

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem class_eq : D.representative x = D.representative y ↔ D.same x y := by
  constructor
  · intro h
    have hx := D.kept x
    rw [h] at hx
    exact hx.trans (D.kept y).symm
  intro h
  refine Prod.ext (funext fun i => ?_) (D.represent.choose_spec.2 _ _ h.2)
  by_cases hi : i.val ∈ D.pins
  · simp [representative,pin,hi,h.1 i hi]
  simp [representative,pin,hi]

theorem measurable_representative (D : Evidence W) :
    Measurable (D.representative (Λ := Λ)) := by
  let e : Pattern 2 Λ := fun i => Stress.Fixed.exterior 0 i.val
  have he : Measurable (fun x : Draw Λ W => (e,x.2)) :=
    measurable_const.prodMk measurable_snd
  exact ((measurable_pin D.pins).comp (measurable_id.prodMk he)).fst.prodMk
    ((measurable_of_finite D.represent.choose).comp measurable_snd)

def reading (D : Evidence W) : Reading (Draw Λ W) where
  view := D.representative
  measurable := D.measurable_representative
  repeat_eq x := class_eq.mpr (D.kept x).symm

theorem view_eq : D.reading.view x = D.reading.view y ↔ D.same x y :=
  class_eq

theorem measurable_fiber (D : Evidence W) (x : Draw Λ W) :
    MeasurableSet {y | D.same x y} := by
  have he : {y | D.same x y} = D.representative ⁻¹' {D.representative x} :=
    Set.ext fun _ => class_eq.symm.trans eq_comm
  rw [he]
  exact D.measurable_representative (measurableSet_singleton _)

end Evidence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Transport

/-! A measurable extension of the microscopic placement from plain words.
Only its restriction to those words will be used in the transport. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

open Network Network.Flow Letter.Period.Magnetic
open Slot (Local Mass point)
open Critical (Spacing)
open Filter Finset Real
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {u s Δ : ℝ}

theorem measurable_plain (F : Frame κ) (u : ℝ) :
    MeasurableSet {w : Local F u | Plain w.val} := by
  suffices h : MeasurableSet {w : Family | Plain w} from measurable_subtypeVal h
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  change MeasurableSet {x : Fin n → Item | ∀ i, (x i).marks = 0}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (Item.measurable_marks.comp
    (measurable_pi_apply i)) (measurableSet_singleton 0)

theorem measurable_shrink (s : ℝ) (a : Spacing) : Measurable (shrink s a) := by
  have hn : Measurable (narrow s a) := by
    have h : Measurable fun x : QFTInfra.Foundation.Point 2 × Spacing × Fin 2 =>
        (s • x.1,a*x.2.1,x.2.2) :=
      (measurable_fst.const_smul s).prodMk
        (((measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)).const_mul a.val).subtype_mk.prodMk
          (measurable_snd.comp measurable_snd))
    exact measurable_inl.comp (h.comp Item.measurable_pin)
  exact measurable_family fun n => (measurable_mk n).comp
    (measurable_pi_iff.mpr fun i => hn.comp (measurable_pi_apply i))

theorem measurable_tariff (F : Frame κ) (C ε : ℝ) : Measurable (tariff F C ε) :=
  ((measurable_of_countable (fun n : ℕ => C^n)).comp measurable_length).mul
    (((Slot.measurable_size F).const_mul _).exp)

variable (hp : 0 ≤ F.protect) (hs : s ≤ 1) (a : Spacing)
    (ha : a.val ≤ s) (ht : ∃ l : ℤ, a.val = F.period^l)

def restrictPlain (w : Local F u) : Local F u :=
  if h : Plain w.val then small hp w hs a ha ht h else w

theorem measurable_restrictPlain :
    Measurable (restrictPlain (u := u) hp hs a ha ht) := by
  suffices h : Measurable fun w : Local F u => (restrictPlain hp hs a ha ht w).val
    from h.subtype_mk
  have he : (fun w : Local F u => (restrictPlain hp hs a ha ht w).val) =
      fun w => if Plain w.val then shrink s a w.val else w.val := by
    funext w
    unfold restrictPlain
    split <;> rfl
  rw [he]
  exact Measurable.ite (measurable_plain F u) ((measurable_shrink s a).comp measurable_subtypeVal)
    measurable_subtypeVal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
